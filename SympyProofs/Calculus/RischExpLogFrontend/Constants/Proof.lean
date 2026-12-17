module

public import SympyProofs.Calculus.RischExpLogFrontend.Constants.Program
public import SympyProofs.Calculus.RischExpLogFrontend.Rules.Proof

/-! The laws of dependent constants keep values. In `K m`, with the atoms as variables, a constant
written in the atoms has, where it is regular, the value of the constant at the values of the
atoms. So a relation checked in `K` holds between the values:

* **Exponentials.** `z = q₀ + Σᵢ qᵢ zᵢ` gives `b = q₀ + Σᵢ qᵢ Zᵢ` for the argument `b`, and
  `exp b = exp(q₀ + Σ qᵢ Zᵢ) Π (exp Zᵢ)^{qᵢ}`, the sum over the logarithms and the product over
  the exponentials, with the lattice of a dependent generator for fractional `qᵢ`.
* **Logarithms.** `c^M = r Πᵢ wᵢ^{kᵢ}` gives `b^M = r Πᵢ Eᵢ^{kᵢ}` for positive real values, so
  `log b = (log r + Σᵢ kᵢ Zᵢ) / M`, with `Zᵢ = log Eᵢ` real. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog

/-- The test `atomFree` decides `AtomFree`. -/
theorem atomFree_iff : ∀ e : Expr, e.atomFree = true ↔ e.AtomFree
  | .atom _ => by simp [Expr.atomFree, Expr.AtomFree]
  | .add a b => by simp [Expr.atomFree, Expr.AtomFree, atomFree_iff a, atomFree_iff b]
  | .mul a b => by simp [Expr.atomFree, Expr.AtomFree, atomFree_iff a, atomFree_iff b]
  | .neg a => by simp [Expr.atomFree, Expr.AtomFree, atomFree_iff a]
  | .inv a => by simp [Expr.atomFree, Expr.AtomFree, atomFree_iff a]
  | .pow a _ => by simp [Expr.atomFree, Expr.AtomFree, atomFree_iff a]
  | .exp a => by simp [Expr.atomFree, Expr.AtomFree, atomFree_iff a]
  | .log a => by simp [Expr.atomFree, Expr.AtomFree, atomFree_iff a]
  | .x => by simp [Expr.atomFree, Expr.AtomFree]
  | .num _ => by simp [Expr.atomFree, Expr.AtomFree]
  | .I => by simp [Expr.atomFree, Expr.AtomFree]
  | .pi => by simp [Expr.atomFree, Expr.AtomFree]
  | .free _ => by simp [Expr.atomFree, Expr.AtomFree]

section Values

variable (ρ' : Values) {m : ℕ} {s : ℝ}

/-- A constant written in the atoms has, where it is regular, its value at the values of the
atoms. -/
theorem constK_hasValue : ∀ (c : Expr) {k : K m}, constK m c = some k → c.Regular ρ' s →
    HasValue (fun i : Fin m => ρ'.atom i) k (c.val ρ' s)
  | .num n, k, h, _ => by
    simp only [constK, Option.some.injEq] at h
    subst h
    simpa [Expr.val] using hasValue_natCast (alphaAt_none _) n
  | .atom i, k, h, _ => by
    simp only [constK] at h
    split at h
    · rename_i hi
      simp only [Option.some.injEq] at h
      subst h
      exact hasValue_gen (alphaAt_none _) ⟨i, hi⟩
    · cases h
  | .add a b, k, h, hr => by
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ka, hka, kb, hkb, rfl⟩ := h
    exact (constK_hasValue a hka hr.1).add (constK_hasValue b hkb hr.2)
  | .mul a b, k, h, hr => by
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ka, hka, kb, hkb, rfl⟩ := h
    exact (constK_hasValue a hka hr.1).mul (constK_hasValue b hkb hr.2)
  | .neg a, k, h, hr => by
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ka, hka, rfl⟩ := h
    exact (constK_hasValue a hka hr).neg
  | .inv a, k, h, hr => by
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ka, hka, h⟩ := h
    split at h
    · cases h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      exact (constK_hasValue a hka hr.1).inv hr.2
  | .pow a j, k, h, hr => by
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ka, hka, h⟩ := h
    split at h
    · cases h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      exact (constK_hasValue a hka hr.1).zpow j hr.2
  | .x, _, h, _ | .I, _, h, _ | .pi, _, h, _ | .free _, _, h, _ | .exp _, _, h, _
  | .log _, _, h, _ => by simp [constK] at h

end Values

/-- The values of the atoms of `st`, a point of `K`. -/
noncomputable def atomPoint (ρ : Values) (st : ConstState) : Fin st.atoms.size → ℂ :=
  fun i => (ρ.withAtoms st.atoms).atom i

/-- An argument written in the atoms keeps the values and regular points of its expression. -/
theorem argIn_spec {L : ℕ} (hL : 0 < L) {st : ConstState}
    (hA : ∀ L', Atom.ePow L' ∈ st.atoms → L' = L) {a c : Expr} (h : argIn L st a = some c)
    (ρ : Values) :
    (∀ s, c.val (ρ.withAtoms st.atoms) s = a.val ρ s) ∧
      ∀ s, a.Regular ρ s → c.Regular (ρ.withAtoms st.atoms) s := by
  unfold argIn at h
  split at h
  · cases h
  · rename_i hf
    have hfree : a.AtomFree := (atomFree_iff a).mp (by simpa using hf)
    split at h
    · rename_i c' st' hrun
      split at h
      · rename_i hsize
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hstep, -, hvals⟩ := constants_spec ρ hL a hfree hrun
        have heq : st'.atoms = st.atoms := by
          have hp := hstep.atoms
          have hl : st'.atoms.toList.length = st.atoms.toList.length := by
            simpa using beq_iff_eq.mp hsize
          exact Array.toList_inj.mp (hp.eq_of_length hl.symm).symm
        obtain ⟨hv, hr, -⟩ := hvals st'.atoms (List.prefix_refl _) fun L' hL' =>
          (hstep.ePow L' hL').elim (hA L') id
        rw [heq] at hv hr
        exact ⟨hv, hr⟩
      · cases h
    · cases h

section Atoms

variable {e e' : Expr} {st : ConstState}

/-- The atoms of `withAtoms` have the values of their expressions at every point. -/
theorem withAtoms_atom_val (he : e.AtomFree) (hw : withAtoms e = .ok (e', st)) (ρ : Values)
    {i : ℕ} {a : Atom} (hi : st.atoms[i]? = some a) (s : ℝ) :
    (ρ.withAtoms st.atoms).atom i = a.toExpr.val ρ s := by
  rw [Values.withAtoms_atom hi]
  exact Expr.val_eq_of_hasX ρ _ ((withAtoms_gens he hw).2 a (Array.mem_of_getElem? hi)) 0 s

/-- The `L` that the check reads from the atom `e^{1/L}` is positive, and it is the `L` of every
such atom. -/
theorem ePowL_spec (he : e.AtomFree) (hw : withAtoms e = .ok (e', st)) :
    0 < ePowL st.atoms ∧ ∀ L', Atom.ePow L' ∈ st.atoms → L' = ePowL st.atoms := by
  obtain ⟨L, hL, hall⟩ := withAtoms_ePow he hw
  unfold ePowL
  cases hf : st.atoms.findSome? ePowOf with
  | none =>
    refine ⟨Nat.one_pos, fun L' hL' => ?_⟩
    have := Array.findSome?_eq_none_iff.mp hf _ hL'
    simp [ePowOf] at this
  | some L₀ =>
    obtain ⟨a, ha, hfa⟩ := Array.exists_of_findSome?_eq_some hf
    cases a with
    | ePow L₁ =>
      simp only [ePowOf, Option.some.injEq] at hfa
      subst hfa
      have h1 := hall L₁ ha
      subst h1
      exact ⟨hL, fun L' hL' => hall L' hL'⟩
    | _ => simp [ePowOf] at hfa

/-- **The atoms of the check have their values**: `z` and `e^z` have the values of their
expressions at the values of the atoms, which are regular where the integrand is, with
`e^z = exp z` for an exponential and `z = log e^z` for a logarithm. -/
theorem atomZ_spec (he : e.AtomFree) (hw : withAtoms e = .ok (e', st)) {i : ℕ} {a : Atom}
    (hi : st.atoms[i]? = some a) {az : AtomZ st.atoms.size}
    (h : atomZ (ePowL st.atoms) st i a = some az) (ρ : Values) {s : ℝ} (hreg : e.Regular ρ s) :
    HasValue (atomPoint ρ st) az.z (az.zExpr.val ρ s) ∧
      HasValue (atomPoint ρ st) az.ez (az.ezExpr.val ρ s) ∧
      az.zExpr.Regular ρ s ∧ az.ezExpr.Regular ρ s ∧
      (az.isExp = true → az.ezExpr.val ρ s = Complex.exp (az.zExpr.val ρ s)) ∧
      (az.isExp = false → az.zExpr.val ρ s = Complex.log (az.ezExpr.val ρ s)) := by
  obtain ⟨hL, hLA⟩ := ePowL_spec he hw
  have hra : a.toExpr.Regular ρ s :=
    withAtoms_atoms_regular he hw a (Array.mem_of_getElem? hi) ρ s hreg
  have hval := withAtoms_atom_val he hw ρ hi s
  unfold atomZ at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨gi, hgi, h⟩ := h
  have hgv : HasValue (atomPoint ρ st) gi (a.toExpr.val ρ s) := by
    have := constK_hasValue (s := s) (ρ.withAtoms st.atoms) (.atom i) hgi trivial
    rwa [Expr.val, hval] at this
  cases a with
  | ePow L' =>
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, hgv, Expr.regular_ofRat ρ _, hra, fun _ => ?_, fun h => by simp at h⟩
    · simpa using hasValue_ratCast (alphaAt_none (atomPoint ρ st)) (1 / (L' : ℚ))
    · simp [Atom.toExpr, Expr.val]
  | logPrime p =>
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨hgv, ?_, hra, trivial, fun h => by simp at h, fun _ => ?_⟩
    · simpa [Expr.val] using hasValue_natCast (alphaAt_none (atomPoint ρ st)) p
    · simp [Atom.toExpr, Expr.val]
  | iPi =>
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨hgv, ?_, hra, trivial, fun h => by simp at h, fun _ => ?_⟩
    · simpa [Expr.val] using (hasValue_one (alphaAt_none (atomPoint ρ st))).neg
    · simp [Atom.toExpr, Expr.val]
  | expOf b =>
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c, hc, z, hz, rfl⟩ := h
    have hb : b.Regular ρ s := by simpa [Atom.toExpr, Expr.Regular] using hra
    obtain ⟨hcv, hcr⟩ := argIn_spec hL hLA hc ρ
    have hzv := constK_hasValue (ρ.withAtoms st.atoms) c hz (hcr s hb)
    rw [hcv s] at hzv
    exact ⟨hzv, hgv, hb, hra, fun _ => by simp [Atom.toExpr, Expr.val], fun h => by simp at h⟩
  | logOf b =>
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c, hc, w, hw', rfl⟩ := h
    have hb : b.Regular ρ s := by simpa [Atom.toExpr, Expr.Regular] using hra.1
    obtain ⟨hcv, hcr⟩ := argIn_spec hL hLA hc ρ
    have hwv := constK_hasValue (ρ.withAtoms st.atoms) c hw' (hcr s hb)
    rw [hcv s] at hwv
    exact ⟨hgv, hwv, hra, hb, fun h => by simp at h, fun _ => by simp [Atom.toExpr, Expr.val]⟩
  | pi | I | root _ _ | free _ => simp at h

end Atoms

section Laws

variable {m : ℕ}

/-- What `atomZ_spec` says of an atom of the check at `s`, at the point `v`. -/
structure AtomZ.Sound (v : Fin m → ℂ) (ρ : Values) (s : ℝ) (az : AtomZ m) : Prop where
  z : HasValue v az.z (az.zExpr.val ρ s)
  ez : HasValue v az.ez (az.ezExpr.val ρ s)
  zReg : az.zExpr.Regular ρ s
  ezReg : az.ezExpr.Regular ρ s
  exp : az.isExp = true → az.ezExpr.val ρ s = Complex.exp (az.zExpr.val ρ s)
  log : az.isExp = false → az.zExpr.val ρ s = Complex.log (az.ezExpr.val ρ s)

/-- A relation that `zRelation` returns holds in `K m`, as it is checked there. -/
theorem zRelation_spec {z : K m} {zs : List (K m)} {q₀ : ℚ} {qs : List ℚ}
    (h : zRelation z zs = some (q₀, qs)) :
    z = (q₀ : K m) + ((qs.zip zs).map fun t => (t.1 : K m) * t.2).sum := by
  unfold zRelation at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, -, h⟩ := h
  split at h
  · rename_i heq
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact beq_iff_eq.mp heq
  · cases h

variable (ρ : Values) (s : ℝ)

theorem val_zSum_foldl : ∀ (ts : List (AtomZ m × ℚ)) (acc : Expr),
    (ts.foldl (fun acc t => .add acc (.mul (Expr.ofRat t.2) t.1.zExpr)) acc).val ρ s =
      acc.val ρ s + (ts.map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum
  | [], acc => by simp
  | t :: ts, acc => by
    rw [List.foldl_cons, val_zSum_foldl ts, List.map_cons, List.sum_cons]
    simp only [Expr.val, Expr.val_ofRat]
    ring

theorem regular_zSum_foldl : ∀ (ts : List (AtomZ m × ℚ)) (acc : Expr),
    (∀ t ∈ ts, t.1.zExpr.Regular ρ s) → acc.Regular ρ s →
    (ts.foldl (fun acc t => .add acc (.mul (Expr.ofRat t.2) t.1.zExpr)) acc).Regular ρ s
  | [], _, _, h => h
  | t :: ts, acc, h, hacc => by
    rw [List.foldl_cons]
    exact regular_zSum_foldl ts _ (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
      ⟨hacc, Expr.regular_ofRat ρ _, h t List.mem_cons_self⟩

/-- A sum over the terms of a relation, without its zero terms, is the sum over the logarithms
plus the sum over the exponentials. -/
theorem sum_terms (f : AtomZ m × ℚ → ℂ) (hf : ∀ t : AtomZ m × ℚ, t.2 = 0 → f t = 0) :
    ∀ ts : List (AtomZ m × ℚ), (ts.map f).sum =
      ((ts.filter fun t => !t.1.isExp && t.2 != 0).map f).sum +
        ((ts.filter fun t => t.1.isExp && t.2 != 0).map f).sum
  | [] => by simp
  | t :: ts => by
    rw [List.map_cons, List.sum_cons, sum_terms f hf ts]
    by_cases hq : t.2 = 0
    · simp [hq, hf t hq]
    · cases ha : t.1.isExp <;> simp [ha, hq] <;> ring

/-- A sum over terms is the sum over the integer coefficients plus the sum over the fractional
ones. -/
theorem sum_den (f : AtomZ m × ℚ → ℂ) : ∀ ts : List (AtomZ m × ℚ), (ts.map f).sum =
    ((ts.filter fun t => t.2.den == 1).map f).sum +
      ((ts.filter fun t => t.2.den != 1).map f).sum
  | [] => by simp
  | t :: ts => by
    rw [List.map_cons, List.sum_cons, sum_den f ts]
    by_cases hd : t.2.den = 1 <;> simp [hd] <;> ring

/-- The factors of the exponentials with integer coefficients: `Π (exp Zᵢ)^{qᵢ} = exp(Σ qᵢ Zᵢ)`. -/
theorem whole_spec {v : Fin m → ℂ} (ts : List (AtomZ m × ℚ))
    (hts : ∀ t ∈ ts, t.1.isExp = true ∧ t.2.den = 1 ∧ AtomZ.Sound v ρ s t.1) :
    (prodPow (ts.map fun t => (t.1.ezExpr, t.2.num))).val ρ s =
      Complex.exp ((ts.map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum) ∧
    (prodPow (ts.map fun t => (t.1.ezExpr, t.2.num))).Regular ρ s := by
  refine ⟨?_, regular_prodPow ρ s _ fun p hp => ?_⟩
  · rw [val_prodPow, List.map_map, Complex.exp_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun t ht => ?_)
    obtain ⟨hexp, hden, hs⟩ := hts t ht
    have hq : ((t.2.num : ℤ) : ℂ) = (t.2 : ℂ) := by
      exact_mod_cast Rat.intCast_num_of_den_eq_one hden
    simp only [Function.comp_apply, hs.exp hexp, ← Complex.exp_int_mul, hq]
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hexp, -, hs⟩ := hts t ht
    exact ⟨hs.ezReg, fun _ => by rw [hs.exp hexp]; exact Complex.exp_ne_zero _⟩

/-- The powers of a lattice basis over the fractional terms: `Π ψᵢ^{tᵢ} = exp(Σ qᵢ Zᵢ)`, by the
coordinates checked. -/
theorem val_pows_fracTerm (fr : List (AtomZ m × ℚ)) {L : ℕ} {B : Array (Array ℤ)}
    {target t : List ℤ}
    (hc : latticeCoords L (fr.zipIdx.map fracTerm).length B target
      (fun j => ((fr.zipIdx.map fracTerm)[j]?.map fun ((_, _, c), _) => c).getD 0) = some t) :
    (prodPow ((B.toList.map (latticePsi L (fr.zipIdx.map fracTerm))).zip t)).val ρ s =
      Complex.exp ((fr.map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum) := by
  rw [val_pows_of_coords ρ s hc]
  congr 1
  have hcoef : ∀ y ∈ (fr.zipIdx.map fracTerm).zipIdx,
      ((((fr.zipIdx.map fracTerm)[y.2]?.map fun ((_, _, c), _) => c).getD 0 : ℚ) : ℂ) *
        y.1.1.1.raw.val ρ s = (y.1.1.2.2 : ℂ) * y.1.1.1.raw.val ρ s := by
    intro y hy
    have hy' : (fr.zipIdx.map fracTerm)[y.2]? = some y.1 := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hy
    simp [hy']
  rw [List.map_congr_left hcoef]
  conv_lhs => rw [show ((fr.zipIdx.map fracTerm).zipIdx.map fun y =>
      (y.1.1.2.2 : ℂ) * y.1.1.1.raw.val ρ s) = ((fr.zipIdx.map fracTerm).zipIdx.map Prod.fst).map
        (fun x => (x.1.2.2 : ℂ) * x.1.1.raw.val ρ s) by rw [List.map_map]; rfl,
    List.zipIdx_map_fst, List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 fr, List.map_map]
  rfl

/-- **The laws of an exponential hold**: where the argument `b` and the atoms of the relation have
their values, `exp b` has the value of its laws, which are regular there. -/
theorem expLaws_holdsOn {R : Set ℝ} {v : Fin m → ℂ} {b c : Expr} {z : K m}
    (hb : ∀ s ∈ R, b.Regular ρ s ∧ HasValue v z (b.val ρ s)) {zs : List (AtomZ m)}
    (hzs : ∀ az ∈ zs, ∀ s ∈ R, AtomZ.Sound v ρ s az) {ls : List Rule}
    (h : expLaws b c z zs = some (some ls)) : ∀ r ∈ ls, Rule.HoldsOn ρ R r := by
  unfold expLaws at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨q₀, qs⟩, hrel, h⟩ := h
  simp only at h
  set terms := zs.zip qs with hterms
  set logPart := terms.filter (fun t => !t.1.isExp && t.2 != 0) with hlog
  set expPart := terms.filter (fun t => t.1.isExp && t.2 != 0) with hexpP
  set frac := expPart.filter (fun t => t.2.den != 1) with hfrac
  set eκ : Expr := (if (logPart.isEmpty && q₀ == 0) = true then Expr.num 1
    else (zSum q₀ logPart).exp) with heκ
  have hsound : ∀ t ∈ terms, ∀ s ∈ R, AtomZ.Sound v ρ s t.1 := fun t ht =>
    hzs t.1 (List.of_mem_zip ht).1
  -- the value of `b`: `q₀ + Σ qᵢ Zᵢ`
  have hbv : ∀ s ∈ R, b.val ρ s = q₀ + (terms.map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum := by
    intro s hs
    have hsum : HasValue v (((qs.zip zs).map fun t => (t.1 : K m) * t.2.z).sum)
        (((qs.zip zs).map fun t => (t.1 : ℂ) * t.2.zExpr.val ρ s).sum) :=
      hasValue_list_sum (alphaAt_none v) _ fun t ht => (hasValue_ratCast (alphaAt_none v) t.1).mul
        (hzs t.2 (List.of_mem_zip ht).2 s hs).z
    have hz := zRelation_spec hrel
    rw [List.zip_map_right, List.map_map] at hz
    have h1 := (hb s hs).2
    rw [hz] at h1
    rw [h1.unique ((hasValue_ratCast (alphaAt_none v) q₀).add hsum), hterms,
      ← List.zip_swap qs zs, List.map_map]
    rfl
  have hsplit : ∀ s, (terms.map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum =
      (logPart.map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum +
        ((expPart.filter fun t => t.2.den == 1).map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum +
        (frac.map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum := by
    intro s
    rw [sum_terms _ (fun t ht => by simp [ht]) terms, sum_den _ expPart]
    ring
  -- `e^κ`, with `κ = q₀ + Σ` over the logarithms
  have heκv : ∀ s ∈ R, eκ.val ρ s = Complex.exp (q₀ + (logPart.map fun t =>
      (t.2 : ℂ) * t.1.zExpr.val ρ s).sum) ∧ eκ.Regular ρ s := by
    intro s hs
    rw [heκ]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
      obtain ⟨hl, hq⟩ := hc
      rw [hl, hq]
      simp [Expr.val, Expr.Regular]
    · refine ⟨?_, regular_zSum_foldl ρ s _ _ (fun t ht => (hsound t
        (List.mem_filter.mp ht).1 s hs).zReg) (Expr.regular_ofRat ρ _)⟩
      simp only [Expr.val, zSum, val_zSum_foldl, Expr.val_ofRat]
  -- the factors of the integer coefficients
  have hwhole : ∀ s ∈ R,
      (prodPow ((expPart.filter fun t => t.2.den == 1).map fun t => (t.1.ezExpr, t.2.num))).val
        ρ s = Complex.exp (((expPart.filter fun t => t.2.den == 1).map fun t =>
          (t.2 : ℂ) * t.1.zExpr.val ρ s).sum) ∧
      (prodPow ((expPart.filter fun t => t.2.den == 1).map fun t =>
        (t.1.ezExpr, t.2.num))).Regular ρ s := by
    intro s hs
    refine whole_spec (v := v) ρ s _ fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := List.mem_filter.mp ht
    obtain ⟨ht3, ht4⟩ := List.mem_filter.mp ht1
    simp only [Bool.and_eq_true] at ht4
    exact ⟨ht4.1, by simpa using ht2, hsound t ht3 s hs⟩
  split at h
  · simp at h
  · split at h
    · rename_i hempty
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      intro s hs
      obtain ⟨hκv, hκr⟩ := heκv s hs
      obtain ⟨hwv, hwr⟩ := hwhole s hs
      have hf0 : (frac.map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum = 0 := by
        simp only [List.isEmpty_iff] at hempty
        rw [hempty]
        simp
      refine ⟨?_, hκr, hwr⟩
      simp only [Expr.ofGen, ↓reduceIte, Expr.val]
      rw [hbv s hs, hsplit s, hf0, add_zero, hκv, hwv, ← Complex.exp_add]
      ring_nf
    · simp only [Option.pure_def, Option.some.injEq] at h
      have hfmem : ∀ t ∈ frac, t ∈ terms := fun t ht =>
        (List.mem_filter.mp (List.mem_filter.mp ht).1).1
      have hraw : ∀ t ∈ frac.zipIdx.map fracTerm, ∀ s ∈ R, t.1.1.raw.Regular ρ s := by
        intro t ht s hs
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
        have hx' : frac[x.2]? = some x.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hx
        exact (hsound x.1 (hfmem x.1 (List.mem_of_getElem? hx')) s hs).zReg
      intro r hr
      rcases latticeRules_mem h r hr with ⟨x, hx, L, B, target, t, hc, rfl⟩ |
          ⟨L, B, target, t, hc, rfl⟩
      · exact latticeRule_holdsOn hraw hx hc
      · intro s hs
        obtain ⟨hκv, hκr⟩ := heκv s hs
        obtain ⟨hwv, hwr⟩ := hwhole s hs
        refine ⟨?_, hκr, regular_pows ρ s L _ B t fun t' ht' => hraw t' ht' s hs, hwr⟩
        have hpows := val_pows_fracTerm ρ s frac hc
        simp only [Expr.ofGen, ↓reduceIte, Expr.val]
        rw [hbv s hs, hsplit s, hκv, hpows, hwv, ← Complex.exp_add, ← Complex.exp_add]
        ring_nf

theorem val_logRhs_foldl : ∀ (ts : List (AtomZ m × ℤ)) (acc : Expr),
    (ts.foldl (fun acc t => if t.2 == 0 then acc else
      .add acc (.mul (Expr.ofRat t.2) t.1.zExpr)) acc).val ρ s =
      acc.val ρ s + (ts.map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum
  | [], acc => by simp
  | t :: ts, acc => by
    rw [List.foldl_cons, val_logRhs_foldl ts, List.map_cons, List.sum_cons]
    by_cases hk : t.2 = 0
    · simp [hk]
    · simp only [show (t.2 == 0) = false by simpa using hk, Bool.false_eq_true, ↓reduceIte,
        Expr.val, Expr.val_ofRat]
      push_cast
      ring

theorem regular_logRhs_foldl : ∀ (ts : List (AtomZ m × ℤ)) (acc : Expr),
    (∀ t ∈ ts, t.2 ≠ 0 → t.1.zExpr.Regular ρ s) → acc.Regular ρ s →
    (ts.foldl (fun acc t => if t.2 == 0 then acc else
      .add acc (.mul (Expr.ofRat t.2) t.1.zExpr)) acc).Regular ρ s
  | [], _, _, h => h
  | t :: ts, acc, h, hacc => by
    rw [List.foldl_cons]
    refine regular_logRhs_foldl ts _ (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) ?_
    by_cases hk : t.2 = 0
    · simp only [hk, beq_self_eq_true, ↓reduceIte]
      exact hacc
    · simp only [show (t.2 == 0) = false by simpa using hk, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hacc, Expr.regular_ofRat ρ _, h t List.mem_cons_self hk⟩

/-- An atom positive by its syntax has a positive real `e^z`, with `z = log e^z` real. -/
theorem AtomZ.Sound.pos {v : Fin m → ℂ} {az : AtomZ m} (hs : AtomZ.Sound v ρ s az)
    (hp : az.positive = true) :
    (az.ezExpr.val ρ s).im = 0 ∧ 0 < (az.ezExpr.val ρ s).re ∧
      az.zExpr.val ρ s = (Real.log (az.ezExpr.val ρ s).re : ℂ) := by
  unfold AtomZ.positive at hp
  cases hexp : az.isExp
  · simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hp
    obtain ⟨h1, h2⟩ := (Expr.realPos_spec ρ az.ezExpr s).2 hp
    refine ⟨h1, h2, ?_⟩
    rw [hs.log hexp, Expr.eq_ofReal_re h1, ← Complex.ofReal_log h2.le]
    simp
  · simp only [hexp, ↓reduceIte] at hp
    have h1 := (Expr.realPos_spec ρ az.zExpr s).1 hp
    have he : az.ezExpr.val ρ s = (Real.exp (az.zExpr.val ρ s).re : ℂ) := by
      rw [hs.exp hexp, Expr.eq_ofReal_re h1, ← Complex.ofReal_exp]
      simp
    rw [he]
    simp only [Complex.ofReal_im, Complex.ofReal_re, Real.exp_pos, Real.log_exp, true_and]
    exact Expr.eq_ofReal_re h1

theorem foldl_lcm_den_pos : ∀ (l : List ℚ) (acc : ℕ), 0 < acc →
    0 < l.foldl (fun l q => l.lcm q.den) acc
  | [], _, h => h
  | q :: l, _, h => foldl_lcm_den_pos l _ (Nat.lcm_pos h q.den_pos)

/-- `log Π fᵢ^{kᵢ} = Σ kᵢ log fᵢ` over the reals, when each `fᵢ` with `kᵢ ≠ 0` is positive. -/
theorem log_prod_zpow {α : Type} (f : α → ℝ) (k : α → ℤ) :
    ∀ l : List α, (∀ a ∈ l, k a ≠ 0 → 0 < f a) →
      0 < (l.map fun a => f a ^ k a).prod ∧
        Real.log ((l.map fun a => f a ^ k a).prod) = (l.map fun a => (k a : ℝ) * Real.log (f a)).sum
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := log_prod_zpow f k l fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha : 0 < f a ^ k a := by
      by_cases hk : k a = 0
      · simp [hk]
      · exact zpow_pos (h a List.mem_cons_self hk) _
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨mul_pos ha h1, ?_⟩
    rw [Real.log_mul ha.ne' h1.ne', h2, Real.log_zpow]

/-- **The law of a logarithm holds**: where `b` and the atoms of the relation have their values,
`log b` has the value of its law, which is regular there. -/
theorem logLaws_holdsOn {R : Set ℝ} {v : Fin m → ℂ} {b : Expr} {w : K m}
    (hb : ∀ s ∈ R, b.Regular ρ s ∧ HasValue v w (b.val ρ s)) {ws : List (AtomZ m)}
    (hws : ∀ az ∈ ws, ∀ s ∈ R, AtomZ.Sound v ρ s az) {ls : List Rule}
    (h : logLaws b w ws = some (some ls)) : ∀ r ∈ ls, Rule.HoldsOn ρ R r := by
  unfold logLaws at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i x _
      dsimp only at h
      split at h
      · cases h
      · rename_i r _
        split at h
        · cases h
        · rename_i hcheck
          split at h
          · rename_i hpos
            simp only [Option.some.injEq] at h
            subst h
            intro rule hrule
            simp only [List.mem_singleton] at hrule
            subst hrule
            have hMpos := foldl_lcm_den_pos (List.map (fun s => -s.toRat) (List.drop 1 x)) 1
              Nat.one_pos
            generalize List.foldl (fun l q => l.lcm q.den) 1
              (List.map (fun s => -s.toRat) (List.drop 1 x)) = M at hMpos hcheck hpos ⊢
            generalize List.map (fun q => (q * (M : ℚ)).num)
              (List.map (fun s => -s.toRat) (List.drop 1 x)) = ks at hcheck hpos ⊢
            have hcheck' : w ^ M = (r : K m) * ((ws.zip ks).map fun t => t.1.ez ^ t.2).prod := by
              simpa using hcheck
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
              beq_iff_eq] at hpos
            obtain ⟨⟨hbpos, hr⟩, hall⟩ := hpos
            intro s hs
            obtain ⟨hbr, hbv⟩ := hb s hs
            have hsound : ∀ t ∈ ws.zip ks, AtomZ.Sound v ρ s t.1 := fun t ht =>
              hws t.1 (List.of_mem_zip ht).1 s hs
            have hfac : ∀ t ∈ ws.zip ks, t.2 ≠ 0 → (t.1.ezExpr.val ρ s).im = 0 ∧
                0 < (t.1.ezExpr.val ρ s).re ∧
                t.1.zExpr.val ρ s = (Real.log (t.1.ezExpr.val ρ s).re : ℂ) := fun t ht hk =>
              (hsound t ht).pos ρ s ((hall t ht).resolve_left hk)
            have hprodv : HasValue v (((ws.zip ks).map fun t => t.1.ez ^ t.2).prod)
                (((ws.zip ks).map fun t => (t.1.ezExpr.val ρ s) ^ t.2).prod) :=
              hasValue_list_prod (alphaAt_none v) _ fun t ht =>
                (hsound t ht).ez.zpow t.2 fun hk h0 => by
                  have := (hfac t ht (by omega)).2.1
                  rw [h0] at this
                  simp at this
            have heq : (b.val ρ s) ^ M = (r : ℂ) *
                ((ws.zip ks).map fun t => (t.1.ezExpr.val ρ s) ^ t.2).prod := by
              have h1 := hbv.pow M
              rw [hcheck'] at h1
              exact h1.unique ((hasValue_ratCast (alphaAt_none v) r).mul hprodv)
            obtain ⟨hbim, hbre⟩ := (Expr.realPos_spec ρ b s).2 hbpos
            have hbeq : b.val ρ s = ((b.val ρ s).re : ℂ) := Expr.eq_ofReal_re hbim
            have hprodR : ((ws.zip ks).map fun t => (t.1.ezExpr.val ρ s) ^ t.2).prod =
                ((((ws.zip ks).map fun t => (t.1.ezExpr.val ρ s).re ^ t.2).prod : ℝ) : ℂ) := by
              rw [show ((((ws.zip ks).map fun t => (t.1.ezExpr.val ρ s).re ^ t.2).prod : ℝ) : ℂ) =
                  Complex.ofRealHom ((ws.zip ks).map fun t => (t.1.ezExpr.val ρ s).re ^ t.2).prod
                  from rfl, map_list_prod, List.map_map]
              refine congrArg List.prod (List.map_congr_left fun t ht => ?_)
              by_cases hk : t.2 = 0
              · simp [hk]
              · simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_zpow]
                rw [← Expr.eq_ofReal_re (hfac t ht hk).1]
            have heqR : (b.val ρ s).re ^ M = (r : ℝ) *
                ((ws.zip ks).map fun t => (t.1.ezExpr.val ρ s).re ^ t.2).prod := by
              have h2 := heq
              rw [hbeq, hprodR] at h2
              exact_mod_cast h2
            obtain ⟨hPpos, hPlog⟩ := log_prod_zpow (fun t : AtomZ m × ℤ => (t.1.ezExpr.val ρ s).re)
              (fun t => t.2) (ws.zip ks) fun t ht hk => (hfac t ht hk).2.1
            have hlog : (M : ℝ) * Real.log (b.val ρ s).re = Real.log r +
                ((ws.zip ks).map fun t => (t.2 : ℝ) * Real.log (t.1.ezExpr.val ρ s).re).sum := by
              rw [← Real.log_pow, heqR, Real.log_mul (by exact_mod_cast hr.ne') hPpos.ne', hPlog]
            have hsumZ : ((ws.zip ks).map fun t => (t.2 : ℂ) * t.1.zExpr.val ρ s).sum =
                ((((ws.zip ks).map fun t =>
                  (t.2 : ℝ) * Real.log (t.1.ezExpr.val ρ s).re).sum : ℝ) : ℂ) := by
              rw [show ((((ws.zip ks).map fun t =>
                  (t.2 : ℝ) * Real.log (t.1.ezExpr.val ρ s).re).sum : ℝ) : ℂ) =
                  Complex.ofRealHom ((ws.zip ks).map fun t =>
                    (t.2 : ℝ) * Real.log (t.1.ezExpr.val ρ s).re).sum from rfl, map_list_sum,
                List.map_map]
              refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
              by_cases hk : t.2 = 0
              · simp [hk]
              · simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_mul,
                  Complex.ofReal_intCast]
                rw [(hfac t ht hk).2.2]
            have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
            have hlogb : Real.log (b.val ρ s).re = (1 / (M : ℝ)) * (Real.log r +
                ((ws.zip ks).map fun t => (t.2 : ℝ) * Real.log (t.1.ezExpr.val ρ s).re).sum) := by
              rw [← hlog]
              field_simp
            refine ⟨?_, ?_⟩
            · simp only [Expr.ofGen, Bool.false_eq_true, ↓reduceIte, Expr.val, logLawRhs,
                val_logRhs_foldl, Expr.val_ofRat]
              rw [hbeq, ← Complex.ofReal_log hbre.le, hlogb, hsumZ,
                show ((r : ℚ) : ℂ) = ((r : ℝ) : ℂ) by norm_cast,
                ← Complex.ofReal_log (by exact_mod_cast hr.le)]
              push_cast
              ring
            · refine ⟨Expr.regular_ofRat ρ _, regular_logRhs_foldl ρ s _ _
                (fun t ht _ => (hsound t ht).zReg) ⟨Expr.regular_ofRat ρ _, ?_⟩⟩
              rw [show Expr.val ρ (Expr.ofRat r) = fun _ => ((r : ℚ) : ℂ) from
                funext (Expr.val_ofRat ρ r)]
              exact Expr.logRegularAt_const.mpr (by exact_mod_cast hr.ne')
          · cases h

end Laws

/-- **The laws of dependent constants hold**: at every point where the integrand `e` is regular,
the laws that `constLaws` gives for the atoms of `withAtoms e` keep values, and their right sides
are regular. -/
theorem constLaws_holdsOn {e e' : Expr} {st : ConstState} (he : e.AtomFree)
    (hw : withAtoms e = .ok (e', st)) {ls : List Rule} (h : constLaws st = some ls)
    (ρ : Values) : ∀ r ∈ ls, Rule.HoldsOn ρ {s | e.Regular ρ s} r := by
  unfold constLaws lawsOf atomChecks at h
  obtain ⟨c, hc, hj⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
  have hcheck : checkAtom st j = .laws ls := by
    split at hj
    · rename_i rs hrs
      simp only [Option.some.injEq] at hj
      subst hj
      exact hrs
    · cases hj
  obtain ⟨hL, hLA⟩ := ePowL_spec he hw
  have hearlier : ∀ az ∈ ((st.atoms.toList.zipIdx.take j).filterMap fun (a, i) =>
      atomZ (ePowL st.atoms) st i a), ∀ s ∈ {s | e.Regular ρ s},
      AtomZ.Sound (atomPoint ρ st) ρ s az := by
    intro az haz s hs
    obtain ⟨⟨a, i⟩, hp, hf⟩ := List.mem_filterMap.mp haz
    have hi : st.atoms[i]? = some a := by
      have := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_mem_take hp)
      simpa using this
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atomZ_spec he hw hi hf ρ hs
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  -- the argument `b` of the atom `j`, regular with its value where `e` is regular
  have harg : ∀ {b c : Expr} {k : K st.atoms.size}, st.atoms[j]? = some (.expOf b) ∨
      st.atoms[j]? = some (.logOf b) → argIn (ePowL st.atoms) st b = some c →
      constK st.atoms.size c = some k → ∀ s ∈ {s | e.Regular ρ s},
      b.Regular ρ s ∧ HasValue (atomPoint ρ st) k (b.val ρ s) := by
    intro b c k hja hc hk s hs
    have hb : b.Regular ρ s := by
      rcases hja with hja | hja
      · have := withAtoms_atoms_regular he hw _ (Array.mem_of_getElem? hja) ρ s hs
        simpa [Atom.toExpr, Expr.Regular] using this
      · have := withAtoms_atoms_regular he hw _ (Array.mem_of_getElem? hja) ρ s hs
        simpa [Atom.toExpr, Expr.Regular] using this.1
    obtain ⟨hcv, hcr⟩ := argIn_spec hL hLA hc ρ
    have hkv := constK_hasValue (ρ.withAtoms st.atoms) c hk (hcr s hb)
    rw [hcv s] at hkv
    exact ⟨hb, hkv⟩
  unfold checkAtom at hcheck
  dsimp only at hcheck
  split at hcheck
  · rename_i b hjb
    split at hcheck
    · cases hcheck
    · rename_i c hc
      split at hcheck
      · cases hcheck
      · rename_i z hz
        split at hcheck
        · cases hcheck
        · cases hcheck
        · rename_i rs hrs
          simp only [AtomCheck.laws.injEq] at hcheck
          subst hcheck
          exact expLaws_holdsOn ρ (harg (Or.inl hjb) hc hz)
            (fun az haz => hearlier az (List.mem_filter.mp haz).1) hrs
  · rename_i b hjb
    split at hcheck
    · cases hcheck
    · rename_i c hc
      split at hcheck
      · cases hcheck
      · rename_i w hwk
        split at hcheck
        · cases hcheck
        · cases hcheck
        · rename_i rs hrs
          simp only [AtomCheck.laws.injEq] at hcheck
          subst hcheck
          exact logLaws_holdsOn ρ (harg (Or.inr hjb) hc hwk)
            (fun az haz => hearlier az (List.mem_filter.mp haz).1) hrs
  · cases hcheck

end SympyProofs.Calculus.RischExpLogFrontend
