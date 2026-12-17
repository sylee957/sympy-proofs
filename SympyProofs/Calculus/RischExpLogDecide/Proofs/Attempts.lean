module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Decide
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Point
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Tower
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Rules
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.GermMap
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Independence

/-! The attempts of `decide`, and realness near the point.

* **The last attempt** is at the given point, its atoms pass their checks, and its tower is built
  from its integrand (`decide_built`). So the tower is admissible, and in it `decide` is sound and
  complete over every algebraically closed `k` that contains the constants
  (`decide_sound_tower`, `decide_complete_tower`). After `not regular` with an argument that is
  `0` at the point, the input is not regular there (`decide_notRegular_zero`). None of these uses a
  conjecture; the attempts are generic in the oracle that decides realness near the point.
* **The attempts keep values** (`attemptsAt_keeps`). With Schanuel's conjecture and an oracle that
  is right at `x₀`, the rules of the attempts are regular at `x₀` and hold near it. So on an open
  preconnected set of regular points around `x₀`, the integrand of the last attempt is regular and
  has the values of the first.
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

open SympyProofs.Calculus.RischExpLog

/-- The last attempt is valid: the integrand after the constants pass is regular at the point,
its atoms pass their checks, and the tower is built from it. -/
def Final.Valid (c : Final) : Prop :=
  c.e.Regular c.x₀ ∧ pass c.e = .field c.C ∧ build c.C c.x₀ c.e = .ok ⟨c.b, c.f⟩

/-- The last attempt is built: it is at the point, its atoms pass their checks, and the tower
is built from its integrand. -/
def Final.Built (c : Final) (x₀ : ℚ) : Prop :=
  c.x₀ = x₀ ∧ pass c.e = .field c.C ∧ build c.C c.x₀ c.e = .ok ⟨c.b, c.f⟩

/-- A run of the constants pass ends with a pass that gives its atoms. -/
theorem constants_atoms : ∀ {fuel : ℕ} {e e' : Expr} {C : ConstField},
    constants fuel e = .ok (e', C) → pass e' = .field C
  | 0, _, _, _, h => by simp [constants] at h
  | fuel + 1, e, e', C, h => by
    unfold constants at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      assumption
    · exact constants_atoms h
    · cases h

/-- The attempts at `x₀` end in a last attempt built at `x₀`. -/
theorem attemptsAt_built {real : Expr → Option Bool} {x₀ : ℚ} {p : ℕ} :
    ∀ {fuel : ℕ} {rs : List (Expr × Expr)} {e : Expr} {ls : List String} {c : Final},
    attemptsAt real x₀ p fuel rs e = (ls, .final c) → c.Built x₀
  | 0, _, _, _, _, h => by simp [attemptsAt] at h
  | fuel + 1, rs, e, ls, c, h => by
    unfold attemptsAt at h
    split at h
    · simp at h
    · rename_i e' C hc
      split at h
      · rename_i b f hb
        simp only [Prod.mk.injEq, AttemptEnd.final.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨rfl, constants_atoms hc, hb⟩
      · simp at h
      · rename_i ls' _
        split_ifs at h
        · simp at h
        · simp at h
        have h3 : (attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).2 = .final c :=
          congrArg Prod.snd h
        exact attemptsAt_built (Prod.ext rfl h3 :
          attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e') =
            ((attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).1, .final c))

/-- With Schanuel's conjecture and an oracle that is right at `x₀`, the attempts at `x₀` from an
integrand regular at `x₀` end in a valid last attempt at `x₀`. -/
theorem attemptsAt_final (hS : SchanuelConjecture) {real : Expr → Option Bool} {x₀ : ℚ}
    {p : ℕ} (hreal : RealOK real x₀) :
    ∀ {fuel : ℕ} {rs : List (Expr × Expr)} {e : Expr} {ls : List String} {c : Final},
    e.Regular x₀ → attemptsAt real x₀ p fuel rs e = (ls, .final c) → c.x₀ = x₀ ∧ c.Valid
  | 0, _, _, _, _, _, h => by simp [attemptsAt] at h
  | fuel + 1, rs, e, ls, c, hr, h => by
    unfold attemptsAt at h
    split at h
    · simp at h
    · rename_i e' C hc
      obtain ⟨-, hreg', hpass⟩ := constants_spec hc hr
      split at h
      · rename_i b f hb
        simp only [Prod.mk.injEq, AttemptEnd.final.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨rfl, hreg' x₀ hr, hpass, hb⟩
      · simp at h
      · rename_i ls' _
        split_ifs at h with h1 h2
        · simp at h
        · simp at h
        have h3 : (attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).2 = .final c :=
          congrArg Prod.snd h
        exact attemptsAt_final hS hreal (Expr.regularAt_spec hS hreal (by simpa using h2))
          (Prod.ext rfl h3 : attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e') =
            ((attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).1, .final c))

/-- The attempts at a precision do not end in `not regular`. -/
theorem attemptsAt_ne_notRegular {real : Expr → Option Bool} {x₀ : ℚ} {p : ℕ} {a : Expr}
    {b : Bool} : ∀ {fuel : ℕ} {rs : List (Expr × Expr)} {e : Expr},
    (attemptsAt real x₀ p fuel rs e).2 ≠ .notRegular a b
  | 0, _, _ => by simp [attemptsAt]
  | fuel + 1, rs, e => by
    unfold attemptsAt
    split
    · simp
    · split
      · simp
      · simp
      · split_ifs
        · simp
        · simp
        · exact attemptsAt_ne_notRegular

/-- The attempts at the precisions `ps` end in a last attempt built at `x₀`. -/
theorem attemptsFrom_built {e : Expr} {x₀ : ℚ} :
    ∀ {reason : String} {ps : List ℕ} {c : Final},
    (attemptsFrom e x₀ reason ps).2 = .final c → c.Built x₀
  | _, [], _, h => by simp [attemptsFrom] at h
  | _, p :: ps, c, h => by
    unfold attemptsFrom at h
    split at h
    · simp at h
    · simp at h
    · exact attemptsFrom_built h
    · split at h
      · exact attemptsFrom_built h
      · rename_i ls' r' _ hr
        have h2 : r' = .final c := h
        subst h2
        exact attemptsAt_built hr

/-- After `not regular` with an argument that is `0`, the attempts at the precisions `ps` are
from an integrand that is not regular at `x₀`. -/
theorem attemptsFrom_notRegular_zero {e : Expr} {x₀ : ℚ} {a : Expr} :
    ∀ {reason : String} {ps : List ℕ},
    (attemptsFrom e x₀ reason ps).2 = .notRegular a false → ¬ e.Regular x₀
  | _, [], h => by simp [attemptsFrom] at h
  | _, p :: ps, h => by
    unfold attemptsFrom at h
    split at h
    · rename_i a' hc
      exact Expr.certify_zero e hc
    · simp at h
    · exact attemptsFrom_notRegular_zero h
    · split at h
      · exact attemptsFrom_notRegular_zero h
      · rename_i ls' r _ hr
        have h2 : r = .notRegular a false := h
        subst h2
        exact absurd (congrArg Prod.snd hr) attemptsAt_ne_notRegular

/-- The attempts end in a last attempt built at the point. -/
theorem attempts_built {e : Expr} {x₀ : ℚ} {c : Final}
    (h : (attempts e x₀).2 = .final c) : c.Built x₀ :=
  attemptsFrom_built h

/-- After `elementary`, the last attempt and the core's integration in its tower. -/
theorem decide_elementary {e : Expr} {x₀ : ℚ} {c : Final}
    {G : Elementary c.C.Γ (c.b.n + 1)} (h : decide e x₀ = .elementary c G) :
    (attempts e x₀).2 = .final c ∧ c.b.tower.integrate c.f = .elementary G := by
  unfold decide at h
  split at h
  · rename_i c' hc
    split at h
    · rename_i G' hG
      simp only [Decision.elementary.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases h
      exact ⟨hc, hG⟩
    · simp at h
  · simp at h
  · simp at h
  · simp at h

/-- After `nonelementary`, the last attempt and the core's integration in its tower. -/
theorem decide_nonelementary {e : Expr} {x₀ : ℚ} {c : Final}
    (h : decide e x₀ = .nonelementary c) :
    (attempts e x₀).2 = .final c ∧ c.b.tower.integrate c.f = .nonelementary := by
  unfold decide at h
  split at h
  · rename_i c' hc
    split at h
    · simp at h
    · rename_i hG
      simp only [Decision.nonelementary.injEq] at h
      subst h
      exact ⟨hc, hG⟩
  · simp at h
  · simp at h
  · simp at h

/-- After `not regular`, the attempts end in `not regular` with the same argument. -/
theorem decide_notRegular_attempts {e a : Expr} {x₀ : ℚ} {b : Bool}
    (h : decide e x₀ = .notRegular a b) : (attempts e x₀).2 = .notRegular a b := by
  unfold decide at h
  split at h
  · split at h <;> simp at h
  · rename_i a' b' ha
    simp only [Decision.notRegular.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ha
  · simp at h
  · simp at h

/-- **The last attempt is built**, after `elementary` or `nonelementary`, at the given
point. -/
theorem decide_built {e : Expr} {x₀ : ℚ} {c : Final}
    (h : (∃ G, decide e x₀ = .elementary c G) ∨ decide e x₀ = .nonelementary c) :
    c.Built x₀ := by
  rcases h with ⟨G, h⟩ | h
  · exact attempts_built (decide_elementary h).1
  · exact attempts_built (decide_nonelementary h).1

/-- **Not regular at a zero.** After `not regular` with an argument that is `0` at the point, the
input is not regular there: a divisor, base of a negative power or argument of a logarithm is
`0` there. -/
theorem decide_notRegular_zero {e a : Expr} {x₀ : ℚ} (h : decide e x₀ = .notRegular a false) :
    ¬ e.Regular x₀ := fun he =>
  attemptsFrom_notRegular_zero (decide_notRegular_attempts h) (Expr.regular_pairIPi he)

/-- **Soundness in the tower.** After `elementary`, the answer integrates the integrand in the
last tower, over every algebraically closed `k` that contains the constants. -/
theorem decide_sound_tower {e : Expr} {x₀ : ℚ} {c : Final}
    {G : Elementary c.C.Γ (c.b.n + 1)} (h : decide e x₀ = .elementary c G)
    (k : Type) [Field k] [Algebra (K c.C.Γ 0) k] [IsAlgClosed k] :
    (G.toModel k).Integrates (c.b.tower.derivation k) (K.val k c.f) :=
  build_sound k (decide_built (.inl ⟨G, h⟩)).2.2 (decide_elementary h).2

/-- **Completeness in the tower.** After `nonelementary`, the integrand has no antiderivative in
an elementary extension of the last tower, over every algebraically closed `k` that contains the
constants. -/
theorem decide_complete_tower {e : Expr} {x₀ : ℚ} {c : Final}
    (h : decide e x₀ = .nonelementary c)
    (k : Type) [Field k] [Algebra (K c.C.Γ 0) k] [IsAlgClosed k] :
    ¬ HasElementaryIntegral (c.b.tower.derivation k) (K.val k c.f) :=
  build_complete k (decide_built (.inr h)).2.2 (decide_nonelementary h).2

open SympyProofs.Calculus.RischExpLog

/-- The points where `e` and the right sides of the rules `rs` are regular are open. -/
theorem isOpen_setOf_rules (e : Expr) (rs : List (Expr × Expr)) :
    IsOpen {s | e.Regular s ∧ ∀ l ∈ rs, l.2.Regular s} := by
  have : ∀ ls : List (Expr × Expr), IsOpen {s | ∀ l ∈ ls, l.2.Regular s} := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.mem_cons, forall_eq_or_imp]
      exact (Expr.isOpen_setOf_regular l.2).inter ih
  exact (Expr.isOpen_setOf_regular e).inter (this rs)

namespace Final

/-- The regular points of the last attempt `c` for an integrand `e`: `e` and the right sides of
the rules are regular. -/
def Regular (c : Final) (e : Expr) (s : ℝ) : Prop := e.Regular s ∧ ∀ l ∈ c.rules, l.2.Regular s

/-- The last attempt keeps the values of `e`: `x₀` is a regular point, and on an open
preconnected `U ∋ x₀` of regular points, the integrand of the last attempt is regular and has
the values of `e`. -/
def Keeps (c : Final) (e : Expr) : Prop :=
  c.Regular e c.x₀ ∧ ∀ U : Set ℝ, IsOpen U → IsPreconnected U → (c.x₀ : ℝ) ∈ U →
    (∀ s ∈ U, c.Regular e s) → ∀ s ∈ U, c.e.Regular s ∧ c.e.val s = e.val s

/-- `I₀` of the last attempt for the input `e`: the connected component of `x₀` among the
regular points for the integrand of the attempts, `e` with `I` and `π` paired. -/
noncomputable def interval (c : Final) (e : Expr) : Set ℝ :=
  connectedComponentIn {s | c.Regular e.pairIPi s} c.x₀

theorem isOpen_setOf_regular (c : Final) (e : Expr) : IsOpen {s | c.Regular e s} :=
  isOpen_setOf_rules e c.rules

theorem isOpen_interval (c : Final) (e : Expr) : IsOpen (c.interval e) :=
  (c.isOpen_setOf_regular _).connectedComponentIn

theorem isPreconnected_interval (c : Final) (e : Expr) : IsPreconnected (c.interval e) :=
  isPreconnected_connectedComponentIn

theorem mem_interval {c : Final} {e : Expr} (h : c.Regular e.pairIPi c.x₀) :
    (c.x₀ : ℝ) ∈ c.interval e :=
  mem_connectedComponentIn h

theorem regular_of_mem_interval {c : Final} {e : Expr} {s : ℝ} (hs : s ∈ c.interval e) :
    c.Regular e.pairIPi s :=
  connectedComponentIn_subset _ _ hs

end Final

/-- **The attempts keep values.** With Schanuel's conjecture and an oracle that is right at `x₀`,
the attempts at `x₀` from `e`,
regular at `x₀`, after the rules `rs` end in a last attempt whose rules are `rs` followed by rules
regular at `x₀`. On an open preconnected `U ∋ x₀` where `e` and these are regular, the integrand
of the last attempt is regular and has the values of `e`. -/
theorem attemptsAt_keeps (hS : SchanuelConjecture) {real : Expr → Option Bool} {x₀ : ℚ}
    {p : ℕ} (hreal : RealOK real x₀) :
    ∀ {fuel : ℕ} {rs : List (Expr × Expr)} {e : Expr} {ls : List String} {c : Final},
    e.Regular x₀ → attemptsAt real x₀ p fuel rs e = (ls, .final c) →
    ∃ rs', c.rules = rs ++ rs' ∧ (∀ l ∈ rs', l.2.Regular x₀) ∧
      ∀ U : Set ℝ, IsOpen U → IsPreconnected U → (x₀ : ℝ) ∈ U →
        (∀ s ∈ U, e.Regular s ∧ ∀ l ∈ rs', l.2.Regular s) →
        ∀ s ∈ U, c.e.Regular s ∧ c.e.val s = e.val s
  | 0, _, _, _, _, _, h => by simp [attemptsAt] at h
  | fuel + 1, rs, e, ls, c, hr, h => by
    unfold attemptsAt at h
    split at h
    · simp at h
    rename_i e' C hc
    obtain ⟨hval, hreg', hpass⟩ := constants_spec hc hr
    split at h
    · simp only [Prod.mk.injEq, AttemptEnd.final.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨[], by simp, by simp, fun U _ _ _ hU s hs => ⟨hreg' s (hU s hs).1, hval s⟩⟩
    · simp at h
    rename_i ls' hb
    split_ifs at h with hls hre
    · simp at h
    · simp at h
    have h3 : (attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).2 = .final c :=
      congrArg Prod.snd h
    have h2 : attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e') =
        ((attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).1, .final c) :=
      Prod.ext rfl h3
    obtain ⟨rs'', hcr, hx₀'', hkeep⟩ :=
      attemptsAt_keeps hS hreal (Expr.regularAt_spec hS hreal (by simpa using hre)) h2
    have hls' : ∀ l ∈ ls', l.2.Regular x₀ := fun l hl =>
      Expr.regularAt_spec hS hreal (by simp at hls; exact hls l.1 l.2 hl)
    refine ⟨ls' ++ rs'', by rw [hcr, List.append_assoc], fun l hl => ?_, ?_⟩
    · rcases List.mem_append.1 hl with hl | hl
      · exact hls' l hl
      · exact hx₀'' l hl
    intro U hUo hUc hx₀ hU
    have hC := pass_valid (hreg' x₀ hr) hpass
    have hrules : ∀ l ∈ ls', ∀ s ∈ U, l.1.val s = l.2.val s :=
      build_rules_hold hC hb hUo hUc hx₀ fun s hs =>
        ⟨hreg' s (hU s hs).1, fun l hl => (hU s hs).2 l (List.mem_append_left _ hl)⟩
    have hkeep' := hkeep U hUo hUc hx₀ fun s hs =>
      ⟨Expr.regular_rewrite_on hUo (fun l hl s hs =>
          ⟨hrules l hl s hs, (hU s hs).2 l (List.mem_append_left _ hl)⟩) hs
          (hreg' s (hU s hs).1),
        fun l hl => (hU s hs).2 l (List.mem_append_right _ hl)⟩
    intro s hs
    refine ⟨(hkeep' s hs).1, ?_⟩
    rw [(hkeep' s hs).2, Expr.val_rewrite_on hrules e' hs, hval s]

open SympyProofs.Calculus.RischExpLog Filter Topology

/-- **The zero test.** With Schanuel's conjecture and an oracle that is right at `t`, the attempts
at `t` from `g`, regular at `t`, end in a last attempt whose integrand is `0` in its tower exactly
when `g` is `0` near `t`. -/
theorem attemptsAt_zero_iff (hS : SchanuelConjecture) {real : Expr → Option Bool} {t : ℚ}
    {p fuel : ℕ} (hreal : RealOK real t) {g : Expr} (hg : g.Regular t) {ls : List String}
    {c : Final} (h : attemptsAt real t p fuel [] g = (ls, .final c)) :
    c.f = 0 ↔ ∀ᶠ s in 𝓝 (t : ℝ), g.val s = 0 := by
  obtain ⟨-, hreg, hpass, hbuild⟩ := attemptsAt_final hS hreal hg h
  obtain ⟨rs', -, hrs, hkeep⟩ := attemptsAt_keeps hS hreal hg h
  set U := connectedComponentIn {s | g.Regular s ∧ ∀ l ∈ rs', l.2.Regular s} (t : ℝ)
  have hUo : IsOpen U := (isOpen_setOf_rules g rs').connectedComponentIn
  have htU : (t : ℝ) ∈ U := mem_connectedComponentIn ⟨hg, hrs⟩
  have hk := hkeep U hUo isPreconnected_connectedComponentIn htU fun s hs =>
    connectedComponentIn_subset _ _ hs
  obtain ⟨hb, hev, hgens⟩ := build_steps hbuild
  have hC : c.C.Valid := pass_valid hreg hpass
  have hval : ∀ s ∈ U, HasValue (pointOf (c.b.gens ++ [Expr.x] ++ c.C.names) s) c.f (g.val s) :=
    fun s hs => (hk s hs).2 ▸ evalIn_hasValue hC hb.length c.e hev (hk s hs).1
  constructor
  · intro hf
    filter_upwards [hUo.mem_nhds htU] with s hs
    exact (hval s hs).unique (hf ▸ hasValue_zero (pointOf_alpha hC hb.length s))
  intro hz
  have hind := pass_indepAt hS hreg hpass
  let _ : Algebra (K c.C.Γ 0) ℂ := (K.evalAt hind).toAlgebra
  have hconst : ∀ (i : Fin (c.C.Γ.vars 0)) (s : ℝ),
      c.C.point s i = algebraMap (K c.C.Γ 0) ℂ (K.gen i) := fun i s => by
    rw [RingHom.algebraMap_toAlgebra, K.evalAt_gen, hC.point_eq s 0]
  have hgreg : ∀ s ∈ U, ∀ g' ∈ c.b.gens, g'.Regular s := fun s hs g' hg' =>
    (hgens g' hg').2 s (hk s hs).1
  obtain ⟨φ, hφ⟩ := hb.exists_germMap hC hconst hUo htU (build_admissible_check hbuild) hgreg
  have hU' : ∀ᶠ s in 𝓝[≠] (t : ℝ), s ∈ U := nhdsWithin_le_nhds (hUo.mem_nhds htU)
  have h0 : Mero.val (t : ℝ) (φ (K.val ℂ c.f)) = (fun _ => 0 : ℝ → ℂ) :=
    hb.germMap_val hconst hφ ((hU'.and (nhdsWithin_le_nhds hz)).mono fun s hs =>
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
    have hc := BoxConsts.make_valid p
    cases hcg : (Expr.add a (.neg (a.conjE (BoxConsts.make p) x₀ p))).certify (BoxConsts.make p)
        x₀ p (realNear d x₀ p) with
    | error f =>
      have h : realNear (d + 1) x₀ p a = none := by simp [realNear, hcg]
      exact ⟨by simp [h], by simp [h]⟩
    | ok r =>
      obtain ⟨hgr, -, -⟩ := Expr.certify_spec hS hc ih _ hcg
      obtain ⟨ra, ha, -⟩ := Expr.bind_eq_ok hcg
      obtain ⟨-, -, hac⟩ := Expr.certify_spec hS hc ih a ha
      cases hat : (attemptsAt (realNear d x₀ p) x₀ p 16 []
          (Expr.add a (.neg (a.conjE (BoxConsts.make p) x₀ p)))).2
      case final cf =>
        have h : realNear (d + 1) x₀ p a = some (Decidable.decide (cf.f = 0)) := by
          simp [realNear, hcg, hat]
        have hz := attemptsAt_zero_iff hS ih hgr (Prod.ext rfl hat :
          attemptsAt (realNear d x₀ p) x₀ p 16 []
              (Expr.add a (.neg (a.conjE (BoxConsts.make p) x₀ p))) = (_, .final cf))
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
    ∀ {reason : String} {ps : List ℕ} {c : Final},
    (attemptsFrom e x₀ reason ps).2 = .final c → c.x₀ = x₀ ∧ c.Valid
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
        have h2 : r' = .final c := h
        subst h2
        have hreal := realNear_ok hS x₀ p realDepth
        exact attemptsAt_final hS hreal
          (Expr.certify_spec hS (BoxConsts.make_valid p) hreal e hc).1 hr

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
      exact Expr.certify_cut hS (BoxConsts.make_valid p) (realNear_ok hS x₀ p realDepth) e hc
    · exact attemptsFrom_notRegular hS h
    · split at h
      · exact attemptsFrom_notRegular hS h
      · rename_i ls' r _ hr
        have h2 : r = .notRegular a b := h
        subst h2
        exact absurd (congrArg Prod.snd hr) attemptsAt_ne_notRegular

/-- With Schanuel's conjecture, the attempts end in a valid last attempt at the point. -/
theorem attempts_final (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final}
    (h : (attempts e x₀).2 = .final c) : c.Valid ∧ c.x₀ = x₀ :=
  (attemptsFrom_final hS h).symm

/-- **The last attempt is valid**, with Schanuel's conjecture, after `elementary` or
`nonelementary`, and at the given point. -/
theorem decide_valid (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final}
    (h : (∃ G, decide e x₀ = .elementary c G) ∨ decide e x₀ = .nonelementary c) :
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
