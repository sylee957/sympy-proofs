module

public import SympyProofs.Calculus.RischExpLogFrontend.Semantics.Proof
public import SympyProofs.Calculus.RischExpLogFrontend.Atoms.Proof

/-! The rules of a dependent generator keep values, with principal branches, on an open interval
where the generators are regular.

* **Exponentials.** `u = κ + Σⱼ cⱼ ηⱼ` holds in the tower, with `κ` constant by `constValue`, so
  `exp u = e^κ Πⱼ θⱼ^{cⱼ}` wherever `e^κ`, written in the atoms, is regular, which is everywhere
  once it is somewhere. The fractional powers are products of powers of the basis `ψᵢ` of their
  lattice, by coordinates checked by multiplying back.
* **Logarithms.** `a′ / a = Σⱼ cⱼ wⱼ` is checked in the tower, so `log a − Σⱼ cⱼ ηⱼ` has
  derivative `0` and is one constant `c₀` on the interval: `log a = Σⱼ cⱼ ηⱼ + c₀`, and the
  logarithm replaced instead has `log aₕ = ±d log a ∓ d Σ_{j ≠ h} cⱼ ηⱼ ∓ d c₀`.
* **`buildIn`.** A case that stops at a dependent generator stops in a tower that the frontend
  builds, so its rules are those of a relation there. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog Filter Topology

variable {pα : Hex.DensePoly ℤ}

section Lists

theorem getElem?_of_mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ {j : ℕ} {x : α} {y : β},
      l[j]? = some x → l'[j]? = some y → f x = some y
  | [], l', h, j, x, y, hx, _ => by simp at hx
  | a :: l, l', h, j, x, y, hx, hy => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some bs =>
        simp only [hfa, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
          subst hx hy
          exact hfa
        | succ j =>
          simp only [List.getElem?_cons_succ] at hx hy
          exact getElem?_of_mapM_some hl hx hy

/-- A sum over `l.zipIdx k` of a function that vanishes off the index `j` is its value at the
element of index `j`. -/
theorem sum_zipIdx_ite {α : Type} (G : α × ℕ → ℂ) :
    ∀ (l : List α) (k j : ℕ) (x : α), l[j - k]? = some x → k ≤ j →
      ((l.zipIdx k).map fun t => if t.2 = j then G t else 0).sum = G (x, j)
  | [], _, _, _, hx, _ => by simp at hx
  | a :: l, k, j, x, hx, hk => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
    by_cases hj : k = j
    · subst hj
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      have h0 : ((l.zipIdx (k + 1)).map fun t => if t.2 = k then G t else 0).sum = 0 :=
        List.sum_eq_zero fun y hy => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
          have := (List.mem_zipIdx ht).1
          simp only [show t.2 ≠ k by omega, ↓reduceIte]
      simp [h0]
    · simp only [hj, ↓reduceIte, zero_add]
      refine sum_zipIdx_ite G l (k + 1) j x ?_ (by omega)
      rw [show j - k = (j - (k + 1)) + 1 by omega, List.getElem?_cons_succ] at hx
      exact hx

theorem list_sum_map_sub {α : Type} (l : List α) (f g : α → ℂ) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_comm {α β : Type} (P : List α) (X : List β) (F : α → β → ℂ) :
    (P.map fun p => (X.map fun x => F p x).sum).sum =
      (X.map fun x => (P.map fun p => F p x).sum).sum := by
  induction P with
  | nil => simp
  | cons p P ih => rw [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]; simp

end Lists

section Exprs

variable (ρ : Values) (s : ℝ)

theorem val_prodPow_foldl : ∀ (fs : List (Expr × ℤ)) (acc : Expr),
    (fs.foldl (fun acc (f, k) => if k == 0 then acc else .mul acc (.pow f k)) acc).val ρ s =
      acc.val ρ s * (fs.map fun p => p.1.val ρ s ^ p.2).prod
  | [], _ => by simp
  | (f, k) :: fs, acc => by
    rw [List.foldl_cons, val_prodPow_foldl fs, List.map_cons, List.prod_cons]
    by_cases hk : k = 0
    · subst hk
      simp
    · simp only [show (k == 0) = false by simpa using hk, Bool.false_eq_true, ↓reduceIte,
        Expr.val]
      ring

theorem val_prodPow (fs : List (Expr × ℤ)) :
    (prodPow fs).val ρ s = (fs.map fun p => p.1.val ρ s ^ p.2).prod := by
  rw [prodPow, val_prodPow_foldl]
  simp [Expr.val]

theorem regular_prodPow_foldl : ∀ (fs : List (Expr × ℤ)) (acc : Expr),
    (∀ p ∈ fs, p.1.Regular ρ s ∧ (p.2 < 0 → p.1.val ρ s ≠ 0)) → acc.Regular ρ s →
      (fs.foldl (fun acc (f, k) => if k == 0 then acc else .mul acc (.pow f k)) acc).Regular ρ s
  | [], _, _, hacc => hacc
  | (f, k) :: fs, acc, h, hacc => by
    rw [List.foldl_cons]
    refine regular_prodPow_foldl fs _ (fun p hp => h p (List.mem_cons_of_mem _ hp)) ?_
    by_cases hk : k = 0
    · simp only [hk, beq_self_eq_true, ↓reduceIte]
      exact hacc
    · simp only [show (k == 0) = false by simpa using hk, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hacc, h (f, k) List.mem_cons_self⟩

theorem regular_prodPow (fs : List (Expr × ℤ))
    (h : ∀ p ∈ fs, p.1.Regular ρ s ∧ (p.2 < 0 → p.1.val ρ s ≠ 0)) : (prodPow fs).Regular ρ s :=
  regular_prodPow_foldl ρ s fs _ h trivial

variable [Alpha pα] {nc n : ℕ}

theorem val_latticePsi_foldl (L : ℕ) (row : Array ℤ) :
    ∀ (l : List (RelTerm nc n × ℕ)) (acc : Expr),
      (l.foldl (fun acc (((h, _, _), _), j) =>
        let r := row.getD j 0
        if r == 0 then acc else .add acc (.mul (Expr.ofRat ((r : ℚ) / L)) h.raw)) acc).val ρ s =
        acc.val ρ s + (l.map fun x => (((row.getD x.2 0 : ℚ) / L : ℚ) : ℂ) *
          x.1.1.1.raw.val ρ s).sum
  | [], _ => by simp
  | ((((h, v, c), j'), j)) :: l, acc => by
    rw [List.foldl_cons, val_latticePsi_foldl L row l, List.map_cons, List.sum_cons]
    dsimp only
    split
    · rename_i hr
      rw [beq_iff_eq.mp hr]
      simp
    · simp only [Expr.val, Expr.val_ofRat]
      ring

theorem regular_latticePsi_foldl (L : ℕ) (row : Array ℤ) :
    ∀ (l : List (RelTerm nc n × ℕ)) (acc : Expr), (∀ x ∈ l, x.1.1.1.raw.Regular ρ s) →
      acc.Regular ρ s →
      (l.foldl (fun acc (((h, _, _), _), j) =>
        let r := row.getD j 0
        if r == 0 then acc else .add acc (.mul (Expr.ofRat ((r : ℚ) / L)) h.raw)) acc).Regular
          ρ s
  | [], _, _, hacc => hacc
  | ((((h, v, c), j'), j)) :: l, acc, hl, hacc => by
    rw [List.foldl_cons]
    refine regular_latticePsi_foldl L row l _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
    dsimp only
    split
    · exact hacc
    · exact ⟨hacc, Expr.regular_ofRat ρ _, hl _ List.mem_cons_self⟩

/-- `ψ` is the exponential of `Σⱼ rowⱼ / L · uⱼ`. -/
theorem val_latticePsi (L : ℕ) (frac : List (RelTerm nc n)) (row : Array ℤ) :
    (latticePsi L frac row).val ρ s = Complex.exp ((frac.zipIdx.map fun x =>
      (((row.getD x.2 0 : ℚ) / L : ℚ) : ℂ) * x.1.1.1.raw.val ρ s).sum) := by
  rw [latticePsi, Expr.val, val_latticePsi_foldl]
  simp [Expr.val]

theorem regular_latticePsi (L : ℕ) (frac : List (RelTerm nc n)) (row : Array ℤ)
    (h : ∀ t ∈ frac, t.1.1.raw.Regular ρ s) : (latticePsi L frac row).Regular ρ s :=
  regular_latticePsi_foldl ρ s L row _ _
    (fun x hx => h x.1 (by simpa using List.mem_zipIdx_iff_getElem?.mp hx |> List.mem_of_getElem?))
    trivial

theorem val_logSum_foldl : ∀ (l : List (RelTerm nc n)) (acc : Expr),
    (l.foldl (fun acc ((h, _, c), _) => if c == 0 then acc else
      .add acc (.mul (Expr.ofRat c) h.term)) acc).val ρ s =
      acc.val ρ s + (l.map fun t => (t.1.2.2 : ℂ) * t.1.1.term.val ρ s).sum
  | [], _ => by simp
  | (((h, v, c), j)) :: l, acc => by
    rw [List.foldl_cons, val_logSum_foldl l, List.map_cons, List.sum_cons]
    dsimp only
    split
    · rename_i hc
      simp [beq_iff_eq.mp hc]
    · simp only [Expr.val, Expr.val_ofRat]
      ring

theorem regular_logSum_foldl : ∀ (l : List (RelTerm nc n)) (acc : Expr),
    (∀ t ∈ l, t.1.1.term.Regular ρ s) → acc.Regular ρ s →
      (l.foldl (fun acc ((h, _, c), _) => if c == 0 then acc else
        .add acc (.mul (Expr.ofRat c) h.term)) acc).Regular ρ s
  | [], _, _, hacc => hacc
  | (((h, v, c), j)) :: l, acc, hl, hacc => by
    rw [List.foldl_cons]
    refine regular_logSum_foldl l _ (fun t ht => hl t (List.mem_cons_of_mem _ ht)) ?_
    dsimp only
    split
    · exact hacc
    · exact ⟨hacc, Expr.regular_ofRat ρ _, hl _ List.mem_cons_self⟩

theorem val_restSum_foldl (j : ℕ) (sd : ℚ) : ∀ (l : List (RelTerm nc n)) (acc : Expr),
    (l.foldl (fun acc ((h', _, c'), j') => if j' == j || c' == 0 then acc else
      .add acc (.mul (Expr.ofRat (-(sd * c'))) h'.term)) acc).val ρ s =
      acc.val ρ s + (l.map fun t =>
        if t.2 = j then 0 else ((-(sd * t.1.2.2) : ℚ) : ℂ) * t.1.1.term.val ρ s).sum
  | [], _ => by simp
  | (((h, v, c), j')) :: l, acc => by
    rw [List.foldl_cons, val_restSum_foldl j sd l, List.map_cons, List.sum_cons]
    dsimp only
    by_cases hj : j' = j
    · simp [hj]
    · by_cases hc : c = 0
      · simp [hj, hc]
      · simp only [show (j' == j) = false by simpa using hj, show (c == 0) = false by
          simpa using hc, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hj, Expr.val,
          Expr.val_ofRat]
        ring

theorem regular_restSum_foldl (j : ℕ) (sd : ℚ) : ∀ (l : List (RelTerm nc n)) (acc : Expr),
    (∀ t ∈ l, t.1.1.term.Regular ρ s) → acc.Regular ρ s →
      (l.foldl (fun acc ((h', _, c'), j') => if j' == j || c' == 0 then acc else
        .add acc (.mul (Expr.ofRat (-(sd * c'))) h'.term)) acc).Regular ρ s
  | [], _, _, hacc => hacc
  | (((h, v, c), j')) :: l, acc, hl, hacc => by
    rw [List.foldl_cons]
    refine regular_restSum_foldl j sd l _ (fun t ht => hl t (List.mem_cons_of_mem _ ht)) ?_
    dsimp only
    split
    · exact hacc
    · exact ⟨hacc, Expr.regular_ofRat ρ _, hl _ List.mem_cons_self⟩

end Exprs

section Lattice

variable [Alpha pα] {nc n : ℕ} (ρ : Values) (s : ℝ)

theorem latticeCoords_spec {L k : ℕ} {B : Array (Array ℤ)} {target : List ℤ} {e : ℕ → ℚ}
    {t : List ℤ} (h : latticeCoords L k B target e = some t) :
    ∀ j < k, ((((B.toList.zip t).map fun (row, ti) => ti * row.getD j 0).sum : ℤ) : ℚ) / L =
      e j := by
  unfold latticeCoords at h
  dsimp only at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h
    subst h
    intro j hj
    exact beq_iff_eq.mp (List.all_eq_true.mp hall j (List.mem_range.mpr hj))
  · cases h

/-- `Πᵢ ψᵢ^{tᵢ}` is the exponential of `Σᵢ tᵢ Σⱼ Bᵢⱼ / L · uⱼ`. -/
theorem val_pows (L : ℕ) (frac : List (RelTerm nc n)) (B : Array (Array ℤ)) (t : List ℤ) :
    (prodPow ((B.toList.map (latticePsi L frac)).zip t)).val ρ s =
      Complex.exp (((B.toList.zip t).map fun p => (p.2 : ℂ) * (frac.zipIdx.map fun x =>
        (((p.1.getD x.2 0 : ℚ) / L : ℚ) : ℂ) * x.1.1.1.raw.val ρ s).sum).sum) := by
  rw [val_prodPow, List.zip_map_left, List.map_map, Complex.exp_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, val_latticePsi]
  rw [← Complex.exp_int_mul]

/-- With coordinates checked by multiplying back, `Πᵢ ψᵢ^{tᵢ} = exp(Σⱼ eⱼ uⱼ)`. -/
theorem val_pows_of_coords {L : ℕ} {frac : List (RelTerm nc n)} {B : Array (Array ℤ)}
    {target : List ℤ} {e : ℕ → ℚ} {t : List ℤ}
    (hc : latticeCoords L frac.length B target e = some t) :
    (prodPow ((B.toList.map (latticePsi L frac)).zip t)).val ρ s =
      Complex.exp ((frac.zipIdx.map fun x => (e x.2 : ℂ) * x.1.1.1.raw.val ρ s).sum) := by
  rw [val_pows]
  congr 1
  simp only [← List.sum_map_mul_left]
  rw [list_sum_comm]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have hxk : x.2 < frac.length := by simpa using (List.mem_zipIdx hx).2.1
  have hchk' : ((B.toList.zip t).map fun p => (p.2 : ℂ) * (p.1.getD x.2 0 : ℂ)).sum /
      (L : ℂ) = (e x.2 : ℂ) := by
    have h1 := latticeCoords_spec hc x.2 hxk
    have h2 : ((((B.toList.zip t).map fun (row, ti) => ti * row.getD x.2 0).sum : ℤ) : ℂ) =
        ((B.toList.zip t).map fun p => (p.2 : ℂ) * (p.1.getD x.2 0 : ℂ)).sum := by
      rw [Int.cast_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      obtain ⟨row, ti⟩ := p
      simp
    rw [← h2]
    exact_mod_cast h1
  have hterm : ((B.toList.zip t).map fun p => (p.2 : ℂ) *
      ((((p.1.getD x.2 0 : ℚ) / L : ℚ) : ℂ) * x.1.1.1.raw.val ρ s)) =
      ((B.toList.zip t).map fun p => (p.2 : ℂ) * (p.1.getD x.2 0 : ℂ) *
        ((L : ℂ)⁻¹ * x.1.1.1.raw.val ρ s)) :=
    List.map_congr_left fun p _ => by push_cast; ring
  rw [hterm, List.sum_map_mul_right, ← hchk']
  ring

theorem regular_pows (L : ℕ) (frac : List (RelTerm nc n)) (B : Array (Array ℤ)) (t : List ℤ)
    (h : ∀ x ∈ frac, x.1.1.raw.Regular ρ s) :
    (prodPow ((B.toList.map (latticePsi L frac)).zip t)).Regular ρ s := by
  refine regular_prodPow ρ s _ fun p hp => ⟨?_, fun _ => ?_⟩
  · obtain ⟨⟨row, ti⟩, -, rfl⟩ := List.mem_map.mp (List.zip_map_left ▸ hp)
    exact regular_latticePsi ρ s L frac row h
  · obtain ⟨⟨row, ti⟩, -, rfl⟩ := List.mem_map.mp (List.zip_map_left ▸ hp)
    simp only [Prod.map_fst, val_latticePsi]
    exact Complex.exp_ne_zero _

end Lattice

section Values

variable [Alpha pα]

theorem hasValue_ratCast {m : ℕ} {v : Fin m → ℂ} (hv : AlphaAt pα v) (q : ℚ) :
    HasValue v (q : K m) q := by
  have h := (hasValue_intCast hv q.num).div (hasValue_natCast hv q.den)
    (by exact_mod_cast q.den_ne_zero)
  have e1 : ((q.num : K m) / (q.den : K m)) = (q : K m) := (Rat.cast_def q).symm
  have e2 : ((q.num : ℂ) / (q.den : ℂ)) = (q : ℂ) := (Rat.cast_def q).symm
  rwa [e1, e2] at h

theorem K.ofBase_ratCast {nc n : ℕ} (q : ℚ) : K.ofBase (nc + n) (q : K nc) = (q : K (nc + n)) := by
  rw [← K.ofBaseHom_apply, map_ratCast]

theorem hasValue_list_sum {m : ℕ} {v : Fin m → ℂ} (hv : AlphaAt pα v) {α : Type}
    {f : α → K m} {g : α → ℂ} :
    ∀ l : List α, (∀ x ∈ l, HasValue v (f x) (g x)) →
      HasValue v ((l.map f).sum) ((l.map g).sum)
  | [], _ => by simpa using hasValue_zero hv
  | x :: l, h => by
    simpa using (h x List.mem_cons_self).add
      (hasValue_list_sum hv l fun y hy => h y (List.mem_cons_of_mem x hy))

theorem hasValue_list_prod {m : ℕ} {v : Fin m → ℂ} (hv : AlphaAt pα v) {α : Type}
    {f : α → K m} {g : α → ℂ} :
    ∀ l : List α, (∀ x ∈ l, HasValue v (f x) (g x)) →
      HasValue v ((l.map f).prod) ((l.map g).prod)
  | [], _ => by simpa using hasValue_one hv
  | x :: l, h => by
    simpa using (h x List.mem_cons_self).mul
      (hasValue_list_prod hv l fun y hy => h y (List.mem_cons_of_mem x hy))

end Values

section Relation

variable [Alpha pα] {nc : ℕ}

/-- A generator as the frontend reads it, on `I`: its argument as parsed has, with the values
`ρ`, the values of its argument with atoms, with `ρ'`, and both, as generators, are regular on
`I`. -/
structure GenArg.Sound (ρ ρ' : Values) (I : Set ℝ) (h : GenArg) : Prop where
  val : ∀ s, h.raw.val ρ s = h.arg.val ρ' s
  regular : ∀ s ∈ I, h.expr.Regular ρ' s
  rawRegular : ∀ s ∈ I, (Expr.ofGen (h.isExp, h.raw)).Regular ρ s

/-- `ηⱼ` of a generator with atoms: its argument for an exponential, and the logarithm itself
otherwise. -/
def GenArg.termA (h : GenArg) : Expr := if h.isExp then h.arg else .log h.arg

variable {ρ ρ' : Values} {I : Set ℝ} {h : GenArg} {s : ℝ}

theorem GenArg.Sound.arg_regular (hs : h.Sound ρ ρ' I) (hsI : s ∈ I) : h.arg.Regular ρ' s := by
  have := hs.regular s hsI
  unfold GenArg.expr at this
  split at this
  · exact this
  · exact this.1

theorem GenArg.Sound.raw_regular (hs : h.Sound ρ ρ' I) (hsI : s ∈ I) : h.raw.Regular ρ s := by
  have := hs.rawRegular s hsI
  unfold Expr.ofGen at this
  split at this
  · exact this
  · exact this.1

theorem GenArg.Sound.log_ne_zero (hs : h.Sound ρ ρ' I) (hexp : h.isExp = false) (hsI : s ∈ I) :
    h.arg.val ρ' s ≠ 0 := by
  have := hs.regular s hsI
  simp only [GenArg.expr, hexp, Bool.false_eq_true, ↓reduceIte, Expr.Regular] at this
  exact this.2.ne_zero

theorem GenArg.Sound.raw_ne_zero (hs : h.Sound ρ ρ' I) (hexp : h.isExp = false) (hsI : s ∈ I) :
    h.raw.val ρ s ≠ 0 := by
  rw [hs.val]
  exact hs.log_ne_zero hexp hsI

theorem GenArg.Sound.term_val (hs : h.Sound ρ ρ' I) (s : ℝ) :
    h.term.val ρ s = h.termA.val ρ' s := by
  unfold GenArg.term GenArg.termA
  split <;> simp [Expr.val, hs.val s]

theorem GenArg.Sound.termA_regular (hs : h.Sound ρ ρ' I) (hsI : s ∈ I) :
    h.termA.Regular ρ' s := by
  have := hs.regular s hsI
  unfold GenArg.termA
  unfold GenArg.expr at this
  split
  · exact hs.arg_regular hsI
  · rename_i hexp
    simpa [hexp] using this

theorem GenArg.Sound.term_regular (hs : h.Sound ρ ρ' I) (hsI : s ∈ I) : h.term.Regular ρ s := by
  have := hs.rawRegular s hsI
  unfold GenArg.term
  unfold Expr.ofGen at this
  split
  · exact hs.raw_regular hsI
  · rename_i hexp
    simpa [hexp] using this

theorem hasValue_relKappa_foldl {n : ℕ} {P : Fin (nc + (n + 1)) → ℂ} {ηv : RelTerm nc n → ℂ} :
    ∀ (l : List (RelTerm nc n)) (acc : K (nc + (n + 1))) (z : ℂ),
      (∀ t ∈ l, HasValue P (termEta t.1.1 t.1.2.1 t.2) (ηv t)) → HasValue P acc z →
      HasValue P (l.foldl (fun acc ((h, v, c), j) =>
          acc - (c : K (nc + (n + 1))) * termEta h v j) acc)
        (z - (l.map fun t => (t.1.2.2 : ℂ) * ηv t).sum)
  | [], _, _, _, hacc => by simpa using hacc
  | (((h, v, c), j)) :: l, acc, z, hl, hacc => by
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    have := hasValue_relKappa_foldl l _ _ (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      (hacc.sub ((hasValue_ratCast hacc.alphaAt c).mul (hl _ List.mem_cons_self)))
    refine this.congr ?_
    ring

theorem hasValue_relSum_foldl {n : ℕ} {P : Fin (nc + (n + 1)) → ℂ}
    {D : K (nc + (n + 1)) → K (nc + (n + 1))} {wv : RelTerm nc n → ℂ} :
    ∀ (l : List (RelTerm nc n)) (acc : K (nc + (n + 1))) (z : ℂ),
      (∀ t ∈ l, HasValue P (logDer D t.1.1.isExp t.1.2.1) (wv t)) → HasValue P acc z →
      HasValue P (l.foldl (fun acc ((h, v, c), _) =>
          acc + (c : K (nc + (n + 1))) * logDer D h.isExp v) acc)
        (z + (l.map fun t => (t.1.2.2 : ℂ) * wv t).sum)
  | [], _, _, _, hacc => by simpa using hacc
  | (((h, v, c), j)) :: l, acc, z, hl, hacc => by
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    have := hasValue_relSum_foldl l _ _ (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      (hacc.add ((hasValue_ratCast hacc.alphaAt c).mul (hl _ List.mem_cons_self)))
    refine this.congr ?_
    ring

/-- A term of the relation over the tower `b`: its generator is variable `j` of `b`, and its
value is `evalIn` of the argument. -/
def TermOf (atom : ℕ → K nc) (b : Built nc) (t : RelTerm nc b.n) : Prop :=
  ∃ hj : t.2 < b.gens.length, b.gens[t.2] = t.1.1 ∧
    evalIn (n := b.n) b.gens atom t.1.1.arg = .ok t.1.2.1

variable {atom : ℕ → K nc} {c : Fin nc → ℂ} {b : Built nc} {t : RelTerm nc b.n}

theorem TermOf.hasValue_v [AlphaFits pα nc] (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i))
    (hn : b.gens.length = b.n) (ht : TermOf atom b t) (hs : t.1.1.Sound ρ ρ' I) (hsI : s ∈ I) :
    HasValue (genPoint ρ' c s b.n b.gens) t.1.2.1 (t.1.1.arg.val ρ' s) :=
  evalIn_hasValue hatom hn s _ ht.2.2 (hs.arg_regular hsI)

theorem TermOf.hasValue_eta [AlphaFits pα nc] (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i))
    (hn : b.gens.length = b.n) (ht : TermOf atom b t) (hs : t.1.1.Sound ρ ρ' I) (hsI : s ∈ I) :
    HasValue (genPoint ρ' c s b.n b.gens) (termEta t.1.1 t.1.2.1 t.2) (t.1.1.termA.val ρ' s) := by
  have hv := ht.hasValue_v hatom hn hs hsI
  obtain ⟨hj, hg, -⟩ := ht
  unfold termEta GenArg.termA
  split
  · exact hv
  · rename_i hexp
    refine (hasValue_gen hv.alphaAt _).congr ?_
    rw [genPoint, towerPoint_gen _ _ _ b.n b.gens _ t.2 hj (Nat.mod_eq_of_lt (by omega))
      (by omega), hg]
    simp [GenArg.expr, hexp]

theorem TermOf.hasValue_logDer [AlphaFits pα nc] (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i))
    (hn : b.gens.length = b.n) (hder : DerValues ρ' c s b.n b.gens b.tower.der)
    (ht : TermOf atom b t) (hs : t.1.1.Sound ρ ρ' I) (hsI : s ∈ I) :
    HasValue (genPoint ρ' c s b.n b.gens) (logDer (K.der b.tower.der) t.1.1.isExp t.1.2.1)
      (t.1.1.termA.dval ρ' s) := by
  unfold logDer GenArg.termA
  split
  · exact der_evalIn_hasValue hatom hn hder _ ht.2.2 (hs.arg_regular hsI)
  · rename_i hexp
    refine ((der_evalIn_hasValue hatom hn hder _ ht.2.2 (hs.arg_regular hsI)).div
      (ht.hasValue_v hatom hn hs hsI) (hs.log_ne_zero (by simpa using hexp) hsI)).congr ?_
    simp [Expr.dval]

/-- `log a − Σⱼ cⱼ ηⱼ` is constant on an open interval where the generators are regular, once
`a′ / a = Σⱼ cⱼ wⱼ` in the tower. -/
theorem log_sub_const [AlphaFits pα nc]
    (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i)) (hn : b.gens.length = b.n)
    (hIo : IsOpen I) (hIc : IsPreconnected I)
    (hder : ∀ s ∈ I, DerValues ρ' c s b.n b.gens b.tower.der) {terms : List (RelTerm nc b.n)}
    (hterms : ∀ t ∈ terms, TermOf atom b t ∧ t.1.1.Sound ρ ρ' I) {g : GenArg}
    (hg : g.Sound ρ ρ' I) (hgl : g.isExp = false) {a : K (nc + (b.n + 1))}
    (ha : evalIn (n := b.n) b.gens atom g.arg = .ok a)
    (hrel : logDer (K.der b.tower.der) g.isExp a = relSum (K.der b.tower.der) terms) :
    ∃ c₀ : ℂ, ∀ s ∈ I, Complex.log (g.raw.val ρ s) =
      (terms.map fun t => (t.1.2.2 : ℂ) * t.1.1.term.val ρ s).sum + c₀ := by
  have hglog : ∀ s ∈ I, (Expr.log g.arg).Regular ρ' s := fun s hsI => by
    simpa [GenArg.expr, hgl] using hg.regular s hsI
  -- the derivatives agree, by the values of the relation in the tower
  have hd : ∀ s ∈ I, (Expr.log g.arg).dval ρ' s =
      (terms.map fun t => (t.1.2.2 : ℂ) * t.1.1.termA.dval ρ' s).sum := by
    intro s hsI
    have h1 : HasValue (genPoint ρ' c s b.n b.gens) (logDer (K.der b.tower.der) g.isExp a)
        ((Expr.log g.arg).dval ρ' s) := by
      rw [hgl, logDer]
      refine ((der_evalIn_hasValue hatom hn (hder s hsI) _ ha (hg.arg_regular hsI)).div
        (evalIn_hasValue hatom hn s _ ha (hg.arg_regular hsI))
        (hg.log_ne_zero hgl hsI)).congr ?_
      simp [Expr.dval]
    have h2 := hasValue_relSum_foldl (P := genPoint ρ' c s b.n b.gens)
      (D := K.der b.tower.der) (wv := fun t => t.1.1.termA.dval ρ' s) terms 0 0
      (fun t ht => (hterms t ht).1.hasValue_logDer hatom hn (hder s hsI) (hterms t ht).2 hsI)
      (hasValue_zero h1.alphaAt)
    rw [← relSum, ← hrel, zero_add] at h2
    exact h1.unique h2
  set F : ℝ → ℂ := fun s => (Expr.log g.arg).val ρ' s -
    (terms.map fun t => (t.1.2.2 : ℂ) * t.1.1.termA.val ρ' s).sum with hF
  have hderF : ∀ s ∈ I, HasDerivAt F 0 s := by
    intro s hsI
    have h1 := Expr.hasDerivAt_val ρ' (Expr.log g.arg) (hglog s hsI)
    have h2 := hasDerivAt_list_sum terms (f := fun t s => (t.1.2.2 : ℂ) * t.1.1.termA.val ρ' s)
      (f' := fun t => (t.1.2.2 : ℂ) * t.1.1.termA.dval ρ' s)
      fun t ht => (Expr.hasDerivAt_val ρ' _ ((hterms t ht).2.termA_regular hsI)).const_mul _
    convert h1.fun_sub h2 using 1
    rw [hd s hsI, sub_self]
  rcases I.eq_empty_or_nonempty with hI | ⟨s₀, hs₀⟩
  · exact ⟨0, fun s hs => by simp [hI] at hs⟩
  refine ⟨F s₀, fun s hsI => ?_⟩
  have hc := eq_of_hasDerivAt_zero hIo hIc hderF hsI hs₀
  have hterm : ∀ s, (terms.map fun t => (t.1.2.2 : ℂ) * t.1.1.term.val ρ s).sum =
      (terms.map fun t => (t.1.2.2 : ℂ) * t.1.1.termA.val ρ' s).sum := fun s => by
    congr 1
    exact List.map_congr_left fun t ht => by rw [(hterms t ht).2.term_val s]
  rw [hterm s, ← hc, hF]
  simp only [Expr.val, hg.val s]
  ring

/-- **The rules of a logarithm hold**, each with its constant: on an open interval where the
generators are regular, `log a = r + c₀` for one constant `c₀`, once `a′ / a = Σⱼ cⱼ wⱼ` in the
tower. -/
theorem logRules_spec [AlphaFits pα nc]
    (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i)) (hn : b.gens.length = b.n)
    (hIo : IsOpen I) (hIc : IsPreconnected I)
    (hder : ∀ s ∈ I, DerValues ρ' c s b.n b.gens b.tower.der)
    {L₀ : List (GenArg × K (nc + (b.n + 1)) × ℚ)}
    (hterms : ∀ t ∈ L₀.zipIdx, TermOf atom b t ∧ t.1.1.Sound ρ ρ' I) {g : GenArg}
    (hg : g.Sound ρ ρ' I) (hgl : g.isExp = false) {a : K (nc + (b.n + 1))}
    (ha : evalIn (n := b.n) b.gens atom g.arg = .ok a)
    (hrel : logDer (K.der b.tower.der) g.isExp a = relSum (K.der b.tower.der) L₀.zipIdx) :
    ∀ r ∈ logRules g L₀.zipIdx, r.1.1 = false ∧
      ∃ c₀ : ℂ, ∀ s ∈ I, (Expr.ofGen r.1).val ρ s = r.2.val ρ s + c₀ ∧ r.2.Regular ρ s := by
  obtain ⟨c₀, hc₀⟩ := log_sub_const hatom hn hIo hIc hder hterms hg hgl ha hrel
  have hreg : ∀ s ∈ I, ∀ t ∈ L₀.zipIdx, t.1.1.term.Regular ρ s := fun s hsI t ht =>
    (hterms t ht).2.term_regular hsI
  -- the general rule: `log a = Σⱼ cⱼ ηⱼ + c₀`
  have hgen : ∀ r ∈ ([((false, g.raw), L₀.zipIdx.foldl (fun acc ((h, _, c), _) =>
      if c == 0 then acc else .add acc (.mul (Expr.ofRat c) h.term)) (.num 0))] : List Rule),
      r.1.1 = false ∧ ∃ c₀ : ℂ, ∀ s ∈ I, (Expr.ofGen r.1).val ρ s = r.2.val ρ s + c₀ ∧
        r.2.Regular ρ s := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    refine ⟨rfl, c₀, fun s hsI => ⟨?_, regular_logSum_foldl ρ s _ _ (hreg s hsI) trivial⟩⟩
    dsimp only
    rw [val_logSum_foldl]
    simp only [Expr.ofGen, Bool.false_eq_true, ↓reduceIte, Expr.val, Nat.cast_zero, zero_add]
    exact hc₀ s hsI
  unfold logRules
  dsimp only
  split
  · rename_i h v cf j hfilt
    split
    · exact hgen
    · rename_i hcase
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, not_or, not_and,
        Decidable.not_not] at hcase
      obtain ⟨hhl, hnum⟩ := hcase
      have hhl' : h.isExp = false := by simpa using hhl
      have hmem : ((h, v, cf), j) ∈ L₀.zipIdx := by
        have : ((h, v, cf), j) ∈ L₀.zipIdx.filter fun t => t.1.2.2.den != 1 := by
          rw [hfilt]; exact List.mem_singleton_self _
        exact (List.mem_filter.mp this).1
      have hsd : ((cf.num : ℚ) * cf.den) * cf = 1 := by
        have h1 : cf * cf.den = cf.num := Rat.mul_den_eq_num cf
        have h2 : (cf.num : ℚ) * cf.num = 1 := by
          by_cases h1 : cf.num = 1
          · rw [h1]; norm_num
          · rw [hnum h1]; norm_num
        calc ((cf.num : ℚ) * cf.den) * cf = (cf.num : ℚ) * (cf * cf.den) := by ring
          _ = 1 := by rw [h1, h2]
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨rfl, -(((cf.num : ℚ) * cf.den : ℚ) : ℂ) * c₀, fun s hsI => ⟨?_, ?_⟩⟩
      · have hl := hc₀ s hsI
        have hth : h.term.val ρ s = Complex.log (h.raw.val ρ s) := by
          simp [GenArg.term, hhl', Expr.val]
        have hsplit := sum_zipIdx_ite (fun t : (GenArg × K (nc + (b.n + 1)) × ℚ) × ℕ =>
          (t.1.2.2 : ℂ) * t.1.1.term.val ρ s) L₀ 0 j (h, v, cf)
          (by simpa using List.mem_zipIdx_iff_getElem?.mp hmem) (Nat.zero_le _)
        have hsplit' : (L₀.zipIdx.map fun t =>
            if t.2 = j then (t.1.2.2 : ℂ) * t.1.1.term.val ρ s else 0).sum =
            (cf : ℂ) * Complex.log (h.raw.val ρ s) := by
          rw [hsplit]
          exact congrArg _ hth
        have hite : ∀ t : (GenArg × K (nc + (b.n + 1)) × ℚ) × ℕ,
            (if t.2 = j then 0 else ((-((cf.num : ℚ) * cf.den * t.1.2.2) : ℚ) : ℂ) *
              t.1.1.term.val ρ s) = -(((cf.num : ℚ) * cf.den : ℚ) : ℂ) *
              ((t.1.2.2 : ℂ) * t.1.1.term.val ρ s -
                if t.2 = j then (t.1.2.2 : ℂ) * t.1.1.term.val ρ s else 0) := fun t => by
          split <;> push_cast <;> ring
        dsimp only
        rw [val_restSum_foldl, List.map_congr_left fun t _ => hite t, List.sum_map_mul_left,
          list_sum_map_sub, hsplit']
        simp only [Expr.ofGen, Bool.false_eq_true, ↓reduceIte, Expr.val, Expr.val_ofRat]
        have hsdC : ((cf.num : ℂ) * (cf.den : ℂ)) * (cf : ℂ) = 1 := by exact_mod_cast hsd
        push_cast
        linear_combination (-((cf.num : ℂ) * (cf.den : ℂ))) * hl +
          (-(Complex.log (h.raw.val ρ s))) * hsdC
      · exact regular_restSum_foldl ρ s j _ _ _ (hreg s hsI)
          ⟨Expr.regular_ofRat ρ _, by simpa [Expr.ofGen, hgl] using hg.rawRegular s hsI⟩
  · exact hgen

theorem sum_filter_den {n : ℕ} (f : RelTerm nc n → ℂ) : ∀ l : List (RelTerm nc n),
    (l.map f).sum = ((l.filter fun ((_, _, c), _) => c.den == 1).map f).sum +
      ((l.filter fun ((_, _, c), _) => c.den != 1).map f).sum
  | [] => by simp
  | t :: l => by
    obtain ⟨⟨h, v, c⟩, j⟩ := t
    rw [List.map_cons, List.sum_cons, sum_filter_den f l]
    by_cases hc : c.den = 1
    · simp [hc]
      ring
    · simp [hc]
      ring

theorem latticeRules_mem {n : ℕ} {g : GenArg} {eκ : Expr} {whole : List (Expr × ℤ)}
    {frac : List (RelTerm nc n)} {rules : List Rule}
    (h : latticeRules g eκ whole frac = some rules) :
    ∀ r ∈ rules,
      (∃ x ∈ frac.zipIdx, ∃ (L : ℕ) (B : Array (Array ℤ)) (target t : List ℤ),
        latticeCoords L frac.length B target (fun j' => if j' == x.2 then 1 else 0) = some t ∧
        r = ((true, x.1.1.1.raw), prodPow ((B.toList.map (latticePsi L frac)).zip t))) ∨
      (∃ (L : ℕ) (B : Array (Array ℤ)) (target t : List ℤ),
        latticeCoords L frac.length B target
          (fun j => (frac[j]?.map fun ((_, _, c), _) => c).getD 0) = some t ∧
        r = ((true, g.raw), .mul eκ (.mul (prodPow ((B.toList.map (latticePsi L frac)).zip t))
          (prodPow whole)))) := by
  unfold latticeRules at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨rs, hm, t, ht, rfl⟩ := h
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨x, hx, hfx⟩ := mem_of_mapM_some hm r hr
    obtain ⟨⟨⟨h, v, cf⟩, j'⟩, j⟩ := x
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hfx
    obtain ⟨t', hc, rfl⟩ := hfx
    exact Or.inl ⟨_, hx, _, _, _, t', hc, rfl⟩
  · simp only [List.mem_singleton] at hr
    exact Or.inr ⟨_, _, _, t, ht, hr⟩

variable {cExpr : K nc → Option Expr}

theorem ratOfC_eq {κc : K nc} {q : ℚ} (h : ratOfC κc = some q) : κc = (q : K nc) := by
  unfold ratOfC at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      subst h
      exact beq_iff_eq.mp heq
    · cases h

/-- `e^κ` has the value `exp κ` where it is regular, which is everywhere once it is somewhere. -/
theorem expConst_spec [AlphaFits pα nc] {κc : K nc} {E : Expr} (hE : expConst cExpr κc = some E)
    (hcE : ∀ κc E, cExpr κc = some E → ∀ s₀, E.Regular ρ s₀ →
      ∀ s, E.Regular ρ s ∧ HasValue c κc (E.val ρ s))
    {s₀ : ℝ} (hreg : E.Regular ρ s₀) {n : ℕ} (gens : List GenArg) :
    ∀ s, E.Regular ρ s ∧ ∀ (t : ℝ) {z : ℂ},
      HasValue (genPoint ρ' c t n gens) (K.ofBase (nc + (n + 1)) κc) z →
        E.val ρ s = Complex.exp z := by
  unfold expConst at hE
  split at hE
  · rename_i q hq
    have hκ := ratOfC_eq hq
    simp only [Option.some.injEq] at hE
    subst hE
    have hz : ∀ (t : ℝ) {z : ℂ},
        HasValue (genPoint ρ' c t n gens) (K.ofBase (nc + (n + 1)) κc) z → z = q := by
      intro t z hz
      rw [hκ, K.ofBase_ratCast] at hz
      exact hz.unique (hasValue_ratCast hz.alphaAt q)
    intro s
    split
    · rename_i hq0
      have hq0' : q = 0 := beq_iff_eq.mp hq0
      exact ⟨trivial, fun t z h => by rw [hz t h, hq0']; simp [Expr.val]⟩
    · exact ⟨Expr.regular_ofRat ρ q, fun t z h => by rw [hz t h]; simp [Expr.val, Expr.val_ofRat]⟩
  · cases hc : cExpr κc with
    | none => simp [hc] at hE
    | some E' =>
      simp only [hc, Option.map_some, Option.some.injEq] at hE
      subst hE
      intro s
      obtain ⟨hr, hv⟩ := hcE κc E' hc s₀ hreg s
      refine ⟨hr, fun t z h => ?_⟩
      show Complex.exp (E'.val ρ s) = _
      rw [(hv.ofBase (ρ := ρ') (t := t) n gens).unique h]

/-- The factors of the integer coefficients: `Πⱼ θⱼ^{cⱼ} = exp(Σⱼ cⱼ ηⱼ)` over them. -/
theorem wholeFactors_spec {terms : List (RelTerm nc b.n)}
    (hterms : ∀ t ∈ terms, TermOf atom b t ∧ t.1.1.Sound ρ ρ' I) (hsI : s ∈ I) :
    (prodPow (wholeFactors terms)).val ρ s = Complex.exp
      (((terms.filter fun ((_, _, c), _) => c.den == 1).map fun t =>
        (t.1.2.2 : ℂ) * t.1.1.termA.val ρ' s).sum) ∧
    (prodPow (wholeFactors terms)).Regular ρ s := by
  have hmem : ∀ t ∈ terms.filter (fun ((_, _, c), _) => c.den == 1),
      t ∈ terms ∧ t.1.2.2.den = 1 := fun t ht => by
    obtain ⟨⟨h, v, cf⟩, j⟩ := t
    simpa using List.mem_filter.mp ht
  refine ⟨?_, regular_prodPow ρ s _ fun p hp => ?_⟩
  · rw [val_prodPow, wholeFactors, List.map_map, Complex.exp_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun t ht => ?_)
    obtain ⟨htm, hden⟩ := hmem t ht
    obtain ⟨⟨h, v, cf⟩, j⟩ := t
    have hs := (hterms _ htm).2
    have hc : ((cf.num : ℤ) : ℂ) = (cf : ℂ) := by
      exact_mod_cast Rat.intCast_num_of_den_eq_one hden
    simp only [Function.comp_apply, GenArg.termA]
    split
    · simp only [Expr.val, ← Complex.exp_int_mul, hc, hs.val s]
    · rename_i hexp
      have hne : h.raw.val ρ s ≠ 0 := hs.raw_ne_zero (by simpa using hexp) hsI
      simp only [Expr.val, ← hs.val s]
      rw [← hc, Complex.exp_int_mul, Complex.exp_log hne]
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨htm, -⟩ := hmem t ht
    obtain ⟨⟨h, v, cf⟩, j⟩ := t
    have hs := (hterms _ htm).2
    dsimp only
    split
    · exact ⟨hs.raw_regular hsI, fun _ => Complex.exp_ne_zero _⟩
    · rename_i hexp
      exact ⟨hs.raw_regular hsI, fun _ => hs.raw_ne_zero (by simpa using hexp) hsI⟩

/-- The rules of the fractional exponents: `exp uⱼ = Πᵢ ψᵢ^{tᵢ}`, with the coordinates checked. -/
theorem latticeRule_holdsOn {n : ℕ} {frac : List (RelTerm nc n)}
    (hraw : ∀ t ∈ frac, ∀ s ∈ I, t.1.1.raw.Regular ρ s) {x : RelTerm nc n × ℕ}
    (hx : x ∈ frac.zipIdx) {L : ℕ} {B : Array (Array ℤ)} {target t : List ℤ}
    (hc : latticeCoords L frac.length B target (fun j' => if j' == x.2 then 1 else 0) = some t) :
    Rule.HoldsOn ρ I ((true, x.1.1.1.raw), prodPow ((B.toList.map (latticePsi L frac)).zip t)) := by
  intro s hsI
  refine ⟨?_, regular_pows ρ s L frac B t fun t' ht' => hraw t' ht' s hsI⟩
  rw [val_pows_of_coords ρ s hc]
  have hx' : frac[x.2 - 0]? = some x.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hx
  have := sum_zipIdx_ite (fun y : RelTerm nc n × ℕ => y.1.1.1.raw.val ρ s) frac 0 x.2 x.1 hx'
    (Nat.zero_le _)
  simp only [Expr.ofGen, ↓reduceIte, Expr.val]
  congr 1
  rw [← this]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  by_cases hy : y.2 = x.2
  · simp [hy]
  · simp [hy]

/-- **The rules of an exponential hold**: on `I`, where the generators are regular,
`exp u = e^κ Πⱼ θⱼ^{cⱼ}` once the constant factor `e^κ` is regular at one point. -/
theorem expRules_spec [AlphaFits pα nc]
    (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i)) (hn : b.gens.length = b.n)
    (hcE : ∀ κc E, cExpr κc = some E → ∀ s₀, E.Regular ρ s₀ →
      ∀ s, E.Regular ρ s ∧ HasValue c κc (E.val ρ s))
    {terms : List (RelTerm nc b.n)} (hterms : ∀ t ∈ terms, TermOf atom b t ∧ t.1.1.Sound ρ ρ' I)
    {g : GenArg} (hg : g.Sound ρ ρ' I) {a : K (nc + (b.n + 1))}
    (ha : evalIn (n := b.n) b.gens atom g.arg = .ok a) {rules : List Rule}
    (h : expRules cExpr g a terms = some rules) :
    ∀ r ∈ rules, r.1.1 = true ∧ ((∃ s₀ ∈ I, r.2.Regular ρ s₀) → Rule.HoldsOn ρ I r) := by
  unfold expRules at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨κc, hκ, eκ, hE, h⟩ := h
  have hκeq := constValue_some hκ
  set Sall : ℝ → ℂ := fun s => (terms.map fun t => (t.1.2.2 : ℂ) * t.1.1.termA.val ρ' s).sum
    with hSall
  set Sw : ℝ → ℂ := fun s => ((terms.filter fun ((_, _, c), _) => c.den == 1).map fun t =>
    (t.1.2.2 : ℂ) * t.1.1.termA.val ρ' s).sum with hSw
  set Sf : ℝ → ℂ := fun s => ((terms.filter fun ((_, _, c), _) => c.den != 1).map fun t =>
    (t.1.2.2 : ℂ) * t.1.1.termA.val ρ' s).sum with hSf
  -- the value of `κ`
  have hκv : ∀ s ∈ I, HasValue (genPoint ρ' c s b.n b.gens) (K.ofBase (nc + (b.n + 1)) κc)
      (g.arg.val ρ' s - Sall s) := by
    intro s hsI
    rw [hκeq, relKappa]
    exact hasValue_relKappa_foldl terms a _
      (fun t ht => (hterms t ht).1.hasValue_eta hatom hn (hterms t ht).2 hsI)
      (evalIn_hasValue hatom hn s _ ha (hg.arg_regular hsI))
  -- `e^κ`, regular once somewhere
  have heκ : ∀ s₀, eκ.Regular ρ s₀ → ∀ s ∈ I, eκ.Regular ρ s ∧
      eκ.val ρ s = Complex.exp (g.arg.val ρ' s - Sall s) := fun s₀ h₀ s hsI =>
    have := expConst_spec (ρ' := ρ') (n := b.n) hE hcE h₀ b.gens s
    ⟨this.1, this.2 s (hκv s hsI)⟩
  -- the generator `exp u`
  have hgv : ∀ s, (Expr.ofGen (true, g.raw)).val ρ s =
      Complex.exp (g.arg.val ρ' s - Sall s) * Complex.exp (Sw s) * Complex.exp (Sf s) := by
    intro s
    rw [← Complex.exp_add, ← Complex.exp_add]
    have : Sall s = Sw s + Sf s := sum_filter_den _ terms
    simp only [Expr.ofGen, ↓reduceIte, Expr.val, hg.val s]
    congr 1
    rw [this]
    ring
  split at h
  · cases h
  · rename_i hany
    have hfexp : ∀ t ∈ terms.filter (fun ((_, _, c), _) => c.den != 1), t.1.1.isExp = true := by
      intro t ht
      have h1 := List.any_eq_false.mp (Bool.eq_false_iff.mpr hany) t ht
      simpa using h1
    have hfmem : ∀ t ∈ terms.filter (fun ((_, _, c), _) => c.den != 1), t ∈ terms := fun t ht =>
      (List.mem_filter.mp ht).1
    -- `Σ` over the fractional terms, as parsed
    have hSf' : ∀ s, Sf s = ((terms.filter fun ((_, _, c), _) => c.den != 1).map fun t =>
        (t.1.2.2 : ℂ) * t.1.1.raw.val ρ s).sum := fun s =>
      congrArg List.sum (List.map_congr_left fun t ht => by
        rw [(hterms t (hfmem t ht)).2.val s, GenArg.termA, hfexp t ht]; rfl)
    have hraw : ∀ t ∈ terms.filter (fun ((_, _, c), _) => c.den != 1), ∀ s ∈ I,
        t.1.1.raw.Regular ρ s := fun t ht s hsI => (hterms t (hfmem t ht)).2.raw_regular hsI
    -- the rule of `g`, with the fractional part `F`
    have hgrule : ∀ F : Expr, (∀ s ∈ I, F.val ρ s = Complex.exp (Sf s) ∧ F.Regular ρ s) →
        (∃ s₀ ∈ I, (Expr.mul eκ (.mul F (prodPow (wholeFactors terms)))).Regular ρ s₀) →
        Rule.HoldsOn ρ I ((true, g.raw), .mul eκ (.mul F (prodPow (wholeFactors terms)))) := by
      rintro F hF ⟨s₀, -, h₀⟩ s hsI
      obtain ⟨hr, hv⟩ := heκ s₀ h₀.1 s hsI
      obtain ⟨hwv, hwr⟩ := wholeFactors_spec hterms hsI
      refine ⟨?_, hr, (hF s hsI).2, hwr⟩
      rw [hgv s]
      simp only [Expr.val, hv, (hF s hsI).1, hwv]
      ring
    split at h
    · rename_i hempty
      simp only [Option.some.injEq] at h
      subst h
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨rfl, fun h₀ => ?_⟩
      obtain ⟨s₀, hs₀, h₀⟩ := h₀
      intro s hsI
      obtain ⟨hr, hv⟩ := heκ s₀ h₀.1 s hsI
      obtain ⟨hwv, hwr⟩ := wholeFactors_spec hterms hsI
      have hf0 : Sf s = 0 := by
        rw [hSf]
        simp only [List.isEmpty_iff] at hempty
        simp [hempty]
      refine ⟨?_, hr, hwr⟩
      rw [hgv s, hf0, Complex.exp_zero, mul_one]
      simp only [Expr.val]
      rw [hv, hwv]
    · intro r hr
      rcases latticeRules_mem h r hr with ⟨x, hx, L, B, target, t, hc, rfl⟩ |
          ⟨L, B, target, t, hc, rfl⟩
      · exact ⟨rfl, fun _ => latticeRule_holdsOn hraw hx hc⟩
      · refine ⟨rfl, hgrule _ (fun s hsI => ⟨?_, regular_pows ρ s L _ B t fun t' ht' =>
          hraw t' ht' s hsI⟩)⟩
        rw [val_pows_of_coords ρ s hc, hSf' s]
        congr 1
        conv_rhs => rw [← List.zipIdx_map_fst 0 (terms.filter fun ((_, _, c), _) => c.den != 1)]
        rw [List.map_map]
        refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
        have hy' : (terms.filter fun ((_, _, c), _) => c.den != 1)[y.2]? = some y.1 := by
          simpa using List.mem_zipIdx_iff_getElem?.mp hy
        simp [hy']

/-- `e^{ηⱼ}` of a term has the value `exp ηⱼ`, with `ηⱼ` as parsed. -/
theorem TermOf.hasValue_termExp [AlphaFits pα nc] (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i))
    (hn : b.gens.length = b.n) (ht : TermOf atom b t) (hs : t.1.1.Sound ρ ρ' I) (hsI : s ∈ I) :
    HasValue (genPoint ρ' c s b.n b.gens) (termExp t.1.1 t.1.2.1 t.2)
      (Complex.exp (t.1.1.term.val ρ s)) := by
  have hv := ht.hasValue_v hatom hn hs hsI
  obtain ⟨hj, hg, -⟩ := ht
  by_cases hexp : t.1.1.isExp = true
  · simp only [termExp, GenArg.term, hexp, ↓reduceIte]
    refine (hasValue_gen hv.alphaAt _).congr ?_
    rw [genPoint, towerPoint_gen _ _ _ b.n b.gens _ t.2 hj (Nat.mod_eq_of_lt (by omega))
      (by omega), hg]
    simp [GenArg.expr, hexp, hs.val s, Expr.val]
  · simp only [termExp, GenArg.term, hexp, Bool.false_eq_true, ↓reduceIte]
    refine hv.congr ?_
    simp only [Expr.val, hs.val s]
    rw [Complex.exp_log (hs.log_ne_zero (by simpa using hexp) hsI)]

theorem foldl_lcm_terms {n : ℕ} : ∀ (l : List (RelTerm nc n)) (acc : ℕ), 0 < acc →
    0 < l.foldl (fun l ((_, _, c), _) => Nat.lcm l c.den) acc ∧
      acc ∣ l.foldl (fun l ((_, _, c), _) => Nat.lcm l c.den) acc ∧
      ∀ t ∈ l, t.1.2.2.den ∣ l.foldl (fun l ((_, _, c), _) => Nat.lcm l c.den) acc
  | [], acc, h => ⟨h, dvd_rfl, by simp⟩
  | ((h', v, c), j) :: l, acc, hacc => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := foldl_lcm_terms l (Nat.lcm acc c.den) (Nat.lcm_pos hacc c.den_pos)
    refine ⟨h1, (Nat.dvd_lcm_left _ _).trans h2, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (Nat.dvd_lcm_right _ _).trans h2
    · exact h3 t ht

theorem num_mul_of_den_dvd {q : ℚ} {d : ℕ} (h : q.den ∣ d) : (((q * d).num : ℤ) : ℚ) = q * d := by
  obtain ⟨e, rfl⟩ := h
  have h1 : q * ((q.den * e : ℕ) : ℚ) = ((q.num * e : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [h1, Rat.num_intCast]

theorem exp_list_sum_map {α : Type} (l : List α) (f : α → ℂ) :
    (l.map fun x => Complex.exp (f x)).prod = Complex.exp (l.map f).sum := by
  rw [Complex.exp_list_sum, List.map_map]
  rfl

/-- **`λ` of the general rule.** `log a = Σⱼ cⱼ ηⱼ + c` has `exp(d c) = a^d Πⱼ (e^{ηⱼ})^{−d cⱼ}`,
the value of `λ`, for a common denominator `d` of the `cⱼ`. -/
theorem logLam_general [AlphaFits pα nc]
    (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i)) (hn : b.gens.length = b.n)
    {L : List (RelTerm nc b.n)} (hterms : ∀ t ∈ L, TermOf atom b t ∧ t.1.1.Sound ρ ρ' I)
    {g : GenArg} (hg : g.Sound ρ ρ' I) (hgl : g.isExp = false) {a : K (nc + (b.n + 1))}
    (ha : evalIn (n := b.n) b.gens atom g.arg = .ok a) (hsI : s ∈ I) (d : ℕ)
    (hd : ∀ t ∈ L, t.1.2.2.den ∣ d) :
    HasValue (genPoint ρ' c s b.n b.gens)
      (a ^ d * (L.map fun ((h, v, c), j) => termExp h v j ^ (-(c * d).num)).prod)
      (Complex.exp (d * ((Expr.ofGen (false, g.raw)).val ρ s -
        (L.foldl (fun (acc : Expr) ((h, _, c), _) => if c == 0 then acc else
          Expr.add acc (Expr.mul (Expr.ofRat c) h.term)) (Expr.num 0)).val ρ s))) := by
  have hA := evalIn_hasValue hatom hn s _ ha (hg.arg_regular hsI)
  have hA0 : g.arg.val ρ' s ≠ 0 := hg.log_ne_zero hgl hsI
  have hP := hasValue_list_prod (v := genPoint ρ' c s b.n b.gens)
    (f := fun ((h, v, c), j) => termExp h v j ^ (-(c * d).num))
    (g := fun x : RelTerm nc b.n => Complex.exp (-(d : ℂ) * ((x.1.2.2 : ℂ) * x.1.1.term.val ρ s)))
    hA.alphaAt L (fun x hx => by
      have hv := ((hterms x hx).1.hasValue_termExp hatom hn (hterms x hx).2 hsI).zpow
        (-(x.1.2.2 * d).num) fun _ => Complex.exp_ne_zero _
      obtain ⟨⟨h, v, c⟩, j⟩ := x
      refine hv.congr ?_
      rw [← Complex.exp_int_mul]
      congr 1
      have := num_mul_of_den_dvd (hd _ hx)
      have e : (((-(c * d).num : ℤ)) : ℂ) = -((c : ℂ) * d) := by
        rw [Int.cast_neg, show (((c * d).num : ℤ) : ℂ) = (((c * d).num : ℚ) : ℂ) by push_cast; rfl,
          this]
        push_cast
        ring
      rw [e]
      ring)
  refine ((hA.pow d).mul hP).congr ?_
  rw [val_logSum_foldl, exp_list_sum_map]
  simp only [Expr.ofGen, Bool.false_eq_true, ↓reduceIte, Expr.val, Nat.cast_zero, zero_add,
    hg.val s]
  rw [List.sum_map_mul_left, mul_sub, Complex.exp_sub, Complex.exp_nat_mul,
    Complex.exp_log hA0, neg_mul, Complex.exp_neg, div_eq_mul_inv]

theorem sum_ite_filter_ne {α : Type} (j : ℕ) (F : α × ℕ → ℂ) : ∀ L : List (α × ℕ),
    (L.map fun t => if t.2 = j then (0 : ℂ) else F t).sum =
      ((L.filter fun t => t.2 != j).map F).sum
  | [] => by simp
  | t :: L => by
    by_cases ht : t.2 = j
    · simp [ht, sum_ite_filter_ne j F L]
    · simp [ht, sum_ite_filter_ne j F L]

/-- **`λ` of the rule of a logarithm replaced instead.** With one fractional coefficient `±1/d` on
the logarithm `log aₕ`, `log aₕ = sd log a − Σ_{j ≠ h} sd cⱼ ηⱼ + c` has
`exp c = aₕ a^{−sd} Π_{j ≠ h} (e^{ηⱼ})^{sd cⱼ}`, the value of `λ`. -/
theorem logLam_variant [AlphaFits pα nc]
    (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i)) (hn : b.gens.length = b.n)
    {L : List (RelTerm nc b.n)} (hterms : ∀ t ∈ L, TermOf atom b t ∧ t.1.1.Sound ρ ρ' I)
    {g : GenArg} (hg : g.Sound ρ ρ' I) (hgl : g.isExp = false) {a : K (nc + (b.n + 1))}
    (ha : evalIn (n := b.n) b.gens atom g.arg = .ok a) (hsI : s ∈ I) {h : GenArg}
    {v : K (nc + (b.n + 1))} {cf : ℚ} {j : ℕ} (hmem : ((h, v, cf), j) ∈ L)
    (hhl : h.isExp = false) (hden : ∀ t ∈ L, t.2 ≠ j → t.1.2.2.den = 1)
    (hsd : ((cf.num : ℚ) * cf.den).den = 1) :
    HasValue (genPoint ρ' c s b.n b.gens)
      (v * a ^ (-((cf.num : ℚ) * cf.den).num) * ((L.filter fun t => t.2 != j).map
        fun ((h', v', c'), j') => termExp h' v' j' ^ (((cf.num : ℚ) * cf.den) * c').num).prod)
      (Complex.exp ((1 : ℕ) * ((Expr.ofGen (false, h.raw)).val ρ s -
        (L.foldl (fun (acc : Expr) ((h', _, c'), j') => if j' == j || c' == 0 then acc else
          Expr.add acc (Expr.mul (Expr.ofRat (-(((cf.num : ℚ) * cf.den) * c'))) h'.term))
          (Expr.mul (Expr.ofRat ((cf.num : ℚ) * cf.den)) (Expr.log g.raw))).val ρ s))) := by
  set sd : ℚ := (cf.num : ℚ) * cf.den with hsd_def
  have hH := (hterms _ hmem).1.hasValue_v hatom hn (hterms _ hmem).2 hsI
  have hH0 : h.arg.val ρ' s ≠ 0 := (hterms _ hmem).2.log_ne_zero hhl hsI
  have hA := evalIn_hasValue hatom hn s _ ha (hg.arg_regular hsI)
  have hA0 : g.arg.val ρ' s ≠ 0 := hg.log_ne_zero hgl hsI
  have hsdZ : ((sd.num : ℤ) : ℚ) = sd := Rat.intCast_num_of_den_eq_one hsd
  have hP := hasValue_list_prod (v := genPoint ρ' c s b.n b.gens)
    (f := fun ((h', v', c'), j') => termExp h' v' j' ^ (sd * c').num)
    (g := fun x : RelTerm nc b.n => Complex.exp ((sd : ℂ) * ((x.1.2.2 : ℂ) * x.1.1.term.val ρ s)))
    hA.alphaAt (L.filter fun t => t.2 != j) (fun x hx => by
      have hxL := (List.mem_filter.mp hx).1
      have hxj : x.2 ≠ j := by simpa using (List.mem_filter.mp hx).2
      have hc' : x.1.2.2.den = 1 := hden _ hxL hxj
      have hv := ((hterms x hxL).1.hasValue_termExp hatom hn (hterms x hxL).2 hsI).zpow
        ((sd * x.1.2.2).num) fun _ => Complex.exp_ne_zero _
      obtain ⟨⟨h', v', c'⟩, j'⟩ := x
      refine hv.congr ?_
      rw [← Complex.exp_int_mul]
      congr 1
      have hint : sd * c' = ((sd.num * c'.num : ℤ) : ℚ) := by
        push_cast
        rw [hsdZ, Rat.intCast_num_of_den_eq_one hc']
      have : (((sd * c').num : ℤ) : ℂ) = (sd : ℂ) * (c' : ℂ) := by
        rw [hint, Rat.num_intCast]
        push_cast
        rw [show ((sd.num : ℤ) : ℂ) = ((sd.num : ℚ) : ℂ) by push_cast; rfl, hsdZ,
          show ((c'.num : ℤ) : ℂ) = ((c'.num : ℚ) : ℂ) by push_cast; rfl,
          Rat.intCast_num_of_den_eq_one hc']
      rw [this]
      ring)
  refine (((hH.mul (hA.zpow (-sd.num) fun _ => hA0)).mul hP).congr ?_)
  rw [val_restSum_foldl, sum_ite_filter_ne, exp_list_sum_map]
  simp only [Expr.ofGen, Bool.false_eq_true, ↓reduceIte, Expr.val, Expr.val_ofRat,
    (hterms _ hmem).2.val s, hg.val s, Nat.cast_one, one_mul]
  have hsdC : ((sd.num : ℤ) : ℂ) = (sd : ℂ) := by
    rw [show ((sd.num : ℤ) : ℂ) = ((sd.num : ℚ) : ℂ) by push_cast; rfl, hsdZ]
  have e1 : g.arg.val ρ' s ^ (-sd.num) =
      Complex.exp (-(sd : ℂ) * Complex.log (g.arg.val ρ' s)) := by
    rw [← hsdC, ← Int.cast_neg, Complex.exp_int_mul, Complex.exp_log hA0]
  have e2 : ((L.filter fun t => t.2 != j).map fun t =>
      (((-(sd * t.1.2.2)) : ℚ) : ℂ) * t.1.1.term.val ρ s).sum =
      -((L.filter fun t => t.2 != j).map fun x =>
        (sd : ℂ) * ((x.1.2.2 : ℂ) * x.1.1.term.val ρ s)).sum := by
    rw [neg_eq_neg_one_mul, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    push_cast
    ring
  rw [e1, e2, sub_eq_add_neg, neg_add, neg_neg, ← neg_mul, Complex.exp_add, Complex.exp_add,
    Complex.exp_log hH0]
  ring

/-- The rule of a dependent logarithm and its `λ` in the tower: `exp(d (log A − r)) = λ` at the
values of the tower on `I`. -/
theorem logLamK_value [AlphaFits pα nc]
    (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i)) (hn : b.gens.length = b.n)
    {L₀ : List (GenArg × K (nc + (b.n + 1)) × ℚ)}
    (hterms : ∀ t ∈ L₀.zipIdx, TermOf atom b t ∧ t.1.1.Sound ρ ρ' I) {g : GenArg}
    (hg : g.Sound ρ ρ' I) (hgl : g.isExp = false) {a : K (nc + (b.n + 1))}
    (ha : evalIn (n := b.n) b.gens atom g.arg = .ok a) :
    ∃ r, logRules g L₀.zipIdx = [r] ∧ 0 < (logLamK a L₀.zipIdx).1 ∧ ∀ s ∈ I,
      HasValue (genPoint ρ' c s b.n b.gens) (logLamK a L₀.zipIdx).2
        (Complex.exp ((logLamK a L₀.zipIdx).1 *
          ((Expr.ofGen r.1).val ρ s - r.2.val ρ s))) := by
  obtain ⟨hd0, -, hdvd⟩ := foldl_lcm_terms L₀.zipIdx 1 Nat.one_pos
  unfold logRules logLamK
  dsimp only
  split
  · rename_i h v cf j hfilt
    split
    · exact ⟨_, rfl, hd0, fun s hsI => logLam_general hatom hn hterms hg hgl ha hsI _ hdvd⟩
    · rename_i hcase
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, not_or, not_and,
        Decidable.not_not] at hcase
      obtain ⟨hhl, hnum⟩ := hcase
      have hhl' : h.isExp = false := by simpa using hhl
      have hfmem : ∀ t ∈ L₀.zipIdx, t.1.2.2.den ≠ 1 → t = ((h, v, cf), j) := by
        intro t ht hdt
        have : t ∈ L₀.zipIdx.filter fun t => t.1.2.2.den != 1 := List.mem_filter.mpr
          ⟨ht, by simpa using hdt⟩
        rw [hfilt] at this
        exact List.mem_singleton.mp this
      have hmem : ((h, v, cf), j) ∈ L₀.zipIdx := by
        have : ((h, v, cf), j) ∈ L₀.zipIdx.filter fun t => t.1.2.2.den != 1 := by
          rw [hfilt]; exact List.mem_singleton_self _
        exact (List.mem_filter.mp this).1
      have hden : ∀ t ∈ L₀.zipIdx, t.2 ≠ j → t.1.2.2.den = 1 := fun t ht htj => by
        by_contra hdt
        exact htj (by rw [hfmem t ht hdt])
      have hsd : ((cf.num : ℚ) * cf.den).den = 1 := by
        have : ((cf.num : ℚ) * cf.den) = ((cf.num * cf.den : ℤ) : ℚ) := by push_cast; rfl
        rw [this, Rat.den_intCast]
      exact ⟨_, rfl, Nat.one_pos, fun s hsI =>
        logLam_variant hatom hn hterms hg hgl ha hsI hmem hhl' hden hsd⟩
  · exact ⟨_, rfl, hd0, fun s hsI => logLam_general hatom hn hterms hg hgl ha hsI _ hdvd⟩

/-- **`λ` of a dependent logarithm.** For the rule `log A = r + c` of `logRules`, the `λ` of
`logLam`, written as a rational or in the atoms, has `exp(d c) = λ` where it is regular:
`exp(d (log A − r)) = λ` on `I`. -/
theorem logLam_spec [AlphaFits pα nc]
    (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i)) (hn : b.gens.length = b.n)
    (hcE : ∀ κc E, cExpr κc = some E → ∀ s₀, E.Regular ρ s₀ →
      ∀ s, E.Regular ρ s ∧ HasValue c κc (E.val ρ s))
    {L₀ : List (GenArg × K (nc + (b.n + 1)) × ℚ)}
    (hterms : ∀ t ∈ L₀.zipIdx, TermOf atom b t ∧ t.1.1.Sound ρ ρ' I) {g : GenArg}
    (hg : g.Sound ρ ρ' I) (hgl : g.isExp = false) {a : K (nc + (b.n + 1))}
    (ha : evalIn (n := b.n) b.gens atom g.arg = .ok a) {d : ℕ} {E : Expr}
    (h : logLam cExpr a L₀.zipIdx = some (d, E)) :
    ∃ r, logRules g L₀.zipIdx = [r] ∧ 0 < d ∧ ∀ s ∈ I, E.Regular ρ s →
      Complex.exp (d * ((Expr.ofGen r.1).val ρ s - r.2.val ρ s)) = E.val ρ s := by
  obtain ⟨r, hr, hd0, hv⟩ := logLamK_value hatom hn hterms hg hgl ha
  unfold logLam at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨lc, hlc, h⟩ := h
  have hlam := constValue_some hlc
  refine ⟨r, hr, ?_, fun s hsI hE => ?_⟩
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hd0
    · obtain ⟨E', -, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      rw [← he.1]
      exact hd0
  have hV := hv s hsI
  rw [← hlam] at hV
  split at h
  · rename_i q hq
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [ratOfC_eq hq, K.ofBase_ratCast] at hV
    rw [hV.unique (hasValue_ratCast hV.alphaAt q), Expr.val_ofRat]
  · obtain ⟨E', hE', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨-, hcv⟩ := hcE lc E' hE' s hE s
    exact hV.unique (hcv.ofBase b.n b.gens)

/-- What a rule of a dependent generator says on `I`: an exponential's holds once its right side
is regular at a point, and a logarithm's holds with a constant `c₀`. -/
def Rule.Valid (ρ : Values) (I : Set ℝ) (r : Rule) : Prop :=
  (r.1.1 = true → (∃ s₀ ∈ I, r.2.Regular ρ s₀) → Rule.HoldsOn ρ I r) ∧
    (r.1.1 = false → ∃ c₀ : ℂ, ∀ s ∈ I, (Expr.ofGen r.1).val ρ s = r.2.val ρ s + c₀ ∧
      r.2.Regular ρ s)

theorem evalIn_ok_of_toOption {n : ℕ} {gens : List GenArg} {e : Expr} {v : K (nc + (n + 1))}
    (h : (evalIn (n := n) gens atom e).toOption = some v) :
    evalIn (n := n) gens atom e = .ok v := by
  cases hx : evalIn (n := n) gens atom e with
  | error _ => simp [hx, Except.toOption] at h
  | ok w => simp [hx, Except.toOption] at h; rw [h]

/-- **The rules of a dependent generator hold.** For a generator `g` of argument value `a` over
a tower `b` that the frontend builds, on an open interval `I` where the generators are regular,
every rule of `Built.relation` is valid. -/
theorem Built.relation_spec [AlphaFits pα nc] (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i))
    (hn : b.gens.length = b.n) (hIo : IsOpen I) (hIc : IsPreconnected I)
    (hder : ∀ s ∈ I, DerValues ρ' c s b.n b.gens b.tower.der)
    (hcE : ∀ κc E, cExpr κc = some E → ∀ s₀, E.Regular ρ s₀ →
      ∀ s, E.Regular ρ s ∧ HasValue c κc (E.val ρ s))
    (hgens : ∀ h ∈ b.gens, h.Sound ρ ρ' I) {g : GenArg} (hg : g.Sound ρ ρ' I)
    {a : K (nc + (b.n + 1))} (ha : evalIn (n := b.n) b.gens atom g.arg = .ok a)
    {rules : List Rule} {lam : Option (ℕ × Expr)}
    (h : b.relation atom cExpr g a = some (rules, lam)) :
    ∀ r ∈ rules, r.Valid ρ I := by
  unfold Built.relation at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vs, hvs, x, -, h⟩ := h
  rw [Tower.derArray_fn] at h
  set cs := (x.drop 1).map fun s => -K.toRat s
  have hterms : ∀ t ∈ (b.gens.zip (vs.zip cs)).zipIdx, TermOf atom b t ∧ t.1.1.Sound ρ ρ' I := by
    intro t ht
    have h1 := List.mem_zipIdx_iff_getElem?.mp ht
    rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some] at h1
    obtain ⟨hg1, hv1, -⟩ := h1
    obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.mp hg1
    have hev := getElem?_of_mapM_some hvs hg1 hv1
    exact ⟨⟨hj, hgj, evalIn_ok_of_toOption hev⟩, hgens _ (List.mem_of_getElem? hg1)⟩
  split at h
  · rename_i hge
    obtain ⟨rs, hrs, hrl⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hrl
    obtain ⟨rfl, -⟩ := hrl
    intro r hr
    obtain ⟨h1, h2⟩ := expRules_spec hatom hn hcE hterms hg ha hrs r hr
    exact ⟨fun _ => h2, fun hf => absurd (h1.symm.trans hf) (by simp)⟩
  · rename_i hgl
    split at h
    · cases h
    · rename_i hchk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hrel : logDer (K.der b.tower.der) g.isExp a =
          relSum (K.der b.tower.der) (b.gens.zip (vs.zip cs)).zipIdx := by
        simpa using hchk
      intro r hr
      obtain ⟨h1, h2⟩ := logRules_spec hatom hn hIo hIc hder hterms hg (by simpa using hgl) ha
        hrel r hr
      exact ⟨fun ht => absurd (h1.symm.trans ht) (by simp), fun _ => h2⟩

theorem except_bind_error {α β : Type} {x : Except Stop α} {f : α → Except Stop β} {e : Stop}
    (h : (x >>= f) = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' => exact Or.inl (by cases h; rfl)
  | ok a => exact Or.inr ⟨a, rfl, h⟩

/-- `evalIn` stops without rules. -/
theorem evalIn_error_rules {n : ℕ} {gens : List GenArg} :
    ∀ (e : Expr) {st : Stop}, evalIn (n := n) gens atom e = .error st →
      st.rules = [] ∧ st.lam = none
  | .x, _, h | .num _, _, h | .atom _, _, h => by
    simp only [evalIn, pure, Except.pure] at h
    cases h
  | .I, _, h | .pi, _, h | .free _, _, h => by
    simp only [evalIn] at h
    cases h
    exact ⟨rfl, rfl⟩
  | .add a b, _, h | .mul a b, _, h => by
    simp only [evalIn] at h
    rcases except_bind_error h with h | ⟨_, -, h⟩
    · exact evalIn_error_rules a h
    · rcases except_bind_error h with h | ⟨_, -, h⟩
      · exact evalIn_error_rules b h
      · cases h
  | .neg a, _, h => by
    simp only [evalIn] at h
    rcases except_bind_error h with h | ⟨_, -, h⟩
    · exact evalIn_error_rules a h
    · cases h
  | .inv a, _, h | .pow a _, _, h => by
    simp only [evalIn] at h
    rcases except_bind_error h with h | ⟨_, -, h⟩
    · exact evalIn_error_rules a h
    · split at h
      · cases h
        exact ⟨rfl, rfl⟩
      · cases h
  | .exp a, _, h | .log a, _, h => by
    simp only [evalIn] at h
    split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl⟩

/-- A step that the frontend adds stops with no rules and no `λ`, or with the rules and the `λ`
of the relation of its generator over the tower. -/
theorem Built.extend_error {b : Built nc} {g : GenArg} {st : Stop}
    (h : b.extend atom cExpr g = .error st) :
    (st.rules = [] ∧ st.lam = none) ∨ ∃ a, evalIn (n := b.n) b.gens atom g.arg = .ok a ∧
      b.relation atom cExpr g a = some (st.rules, st.lam) := by
  unfold Built.extend at h
  split at h
  · rename_i s hs
    cases h
    exact Or.inl (evalIn_error_rules _ hs)
  · rename_i a ha
    split at h
    · cases h
      exact Or.inl ⟨rfl, rfl⟩
    · split at h
      · cases h
      · cases h
        cases hr : b.relation atom cExpr g a with
        | none => exact Or.inl (by simp)
        | some p => exact Or.inr ⟨a, ha, by simp [hr]⟩

/-- The towers of the frontend on `I`: the length of the generators, the derivatives of the
variables at the values of those of the coordinates, and generators as the frontend reads them. -/
def Built.SoundOn (ρ ρ' : Values) (c : Fin nc → ℂ) (I : Set ℝ) (b : Built nc) : Prop :=
  b.gens.length = b.n ∧ (∀ s ∈ I, DerValues ρ' c s b.n b.gens b.tower.der) ∧
    ∀ h ∈ b.gens, h.Sound ρ ρ' I

theorem Built.SoundOn.extend [AlphaFits pα nc]
    (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i)) {b : Built nc}
    (hb : b.SoundOn ρ ρ' c I) {g : GenArg} (hg : g.Sound ρ ρ' I) {b' : Built nc}
    (h : b.extend atom cExpr g = .ok b') : b'.SoundOn ρ ρ' c I := by
  obtain ⟨a, ha, rfl⟩ := Built.extend_ok h
  obtain ⟨hn, hder, hgens⟩ := hb
  refine ⟨by simp [hn], fun s hsI => ?_, fun h hh => ?_⟩
  · have hs := DerValues.step hatom hn (hder s hsI) ha (hg.regular s hsI)
    rw [← stepTower_der] at hs
    exact hs
  · rcases List.mem_cons.mp hh with rfl | hh
    · exact hg
    · exact hgens h hh

/-- Steps that the frontend adds stop with no rules, or with the rules of a relation over a tower
that it builds. -/
theorem Built.foldlM_extend_error [AlphaFits pα nc] (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i)) :
    ∀ (gs : List GenArg) (b : Built nc) {st : Stop}, (∀ g ∈ gs, g.Sound ρ ρ' I) →
      b.SoundOn ρ ρ' c I → gs.foldlM (fun b g => b.extend atom cExpr g) b = .error st →
      (st.rules = [] ∧ st.lam = none) ∨ ∃ b' : Built nc, b'.SoundOn ρ ρ' c I ∧
        ∃ g : GenArg, g.Sound ρ ρ' I ∧ ∃ a, evalIn (n := b'.n) b'.gens atom g.arg = .ok a ∧
          b'.relation atom cExpr g a = some (st.rules, st.lam)
  | [], b, st, _, _, h => by
    simp only [List.foldlM, pure, Except.pure] at h
    cases h
  | g :: gs, b, st, hgs, hb, h => by
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
    cases hx : b.extend atom cExpr g with
    | error e =>
      simp only [hx] at h
      cases h
      rcases Built.extend_error hx with h0 | ⟨a, ha, hr⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b, hb, g, hgs g List.mem_cons_self, a, ha, hr⟩
    | ok b₁ =>
      simp only [hx] at h
      exact Built.foldlM_extend_error hatom gs b₁
        (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
        (hb.extend hatom (hgs g List.mem_cons_self) hx) h

/-- **The rules of `buildIn` hold.** When the frontend stops at a dependent generator of `e`, on
an open interval `I` where `e` is regular, with the generators as parsed regular there and of the
values of their arguments with atoms, every rule is valid. -/
theorem buildIn_rules [AlphaFits pα nc]
    (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i)) (hIo : IsOpen I)
    (hIc : IsPreconnected I)
    (hcE : ∀ κc E, cExpr κc = some E → ∀ s₀, E.Regular ρ s₀ →
      ∀ s, E.Regular ρ s ∧ HasValue c κc (E.val ρ s))
    {raw : List ((Bool × Expr) × Expr)} (hraw : ∀ r ∈ raw, ∀ s, r.2.val ρ s = r.1.2.val ρ' s)
    (hrawReg : ∀ r ∈ raw, ∀ s ∈ I, (Expr.ofGen (r.1.1, r.2)).Regular ρ s) {e : Expr}
    (he : ∀ s ∈ I, e.Regular ρ' s) {st : Stop} (h : buildIn atom cExpr raw e = .error st) :
    ∀ r ∈ st.rules, r.Valid ρ I := by
  unfold buildIn at h
  split at h
  · cases h
    simp
  · rename_i gs hgs
    have hsound : ∀ g ∈ gs, g.Sound ρ ρ' I := by
      intro g hg
      obtain ⟨p, hp, hpg⟩ := mem_of_mapM_some hgs g hg
      simp only [Option.map_eq_some_iff] at hpg
      obtain ⟨r, hr, rfl⟩ := hpg
      obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.mp hr
      have hmem : (p, r) ∈ raw := by rw [hl]; simp
      refine ⟨fun s => hraw _ hmem s, fun s hsI => ?_, fun s hsI => hrawReg _ hmem s hsI⟩
      simpa [GenArg.expr] using generators_regular e [] (he s hsI) (by simp) p hp
    split at h
    · rename_i s hfold
      cases h
      rcases Built.foldlM_extend_error hatom gs _ hsound
          ⟨rfl, fun s _ => derValues_x ρ' (hatom 0).alphaAt s, by simp⟩ hfold with h0 |
          ⟨b', ⟨hn, hder, hgens⟩, g, hg, a, ha, hr⟩
      · simp [h0.1]
      · exact Built.relation_spec hatom hn hIo hIc hder hcE hgens hg ha hr
    · split at h
      · rename_i s hs
        cases h
        simp [(evalIn_error_rules _ hs).1]
      · cases h

theorem logRules_isLog {n : ℕ} (g : GenArg) (terms : List (RelTerm nc n)) :
    ∀ r ∈ logRules g terms, r.1.1 = false := by
  unfold logRules
  dsimp only
  split
  · split <;> simp
  · simp

/-- **`λ` of `Built.relation`.** The `λ` of a dependent logarithm comes with its one rule
`log A = r + c`, and `exp(d (log A − r)) = λ` on `I` where `λ` is regular. -/
theorem Built.relation_lam [AlphaFits pα nc] (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i))
    (hn : b.gens.length = b.n)
    (hcE : ∀ κc E, cExpr κc = some E → ∀ s₀, E.Regular ρ s₀ →
      ∀ s, E.Regular ρ s ∧ HasValue c κc (E.val ρ s))
    (hgens : ∀ h ∈ b.gens, h.Sound ρ ρ' I) {g : GenArg} (hg : g.Sound ρ ρ' I)
    {a : K (nc + (b.n + 1))} (ha : evalIn (n := b.n) b.gens atom g.arg = .ok a)
    {rules : List Rule} {lam : Option (ℕ × Expr)}
    (h : b.relation atom cExpr g a = some (rules, lam)) {d : ℕ} {E : Expr}
    (hl : lam = some (d, E)) :
    ∃ r, rules = [r] ∧ r.1.1 = false ∧ 0 < d ∧ ∀ s ∈ I, E.Regular ρ s →
      Complex.exp (d * ((Expr.ofGen r.1).val ρ s - r.2.val ρ s)) = E.val ρ s := by
  subst hl
  unfold Built.relation at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vs, hvs, x, -, h⟩ := h
  set cs := (x.drop 1).map fun s => -K.toRat s
  have hterms : ∀ t ∈ (b.gens.zip (vs.zip cs)).zipIdx, TermOf atom b t ∧ t.1.1.Sound ρ ρ' I := by
    intro t ht
    have h1 := List.mem_zipIdx_iff_getElem?.mp ht
    rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some] at h1
    obtain ⟨hg1, hv1, -⟩ := h1
    obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.mp hg1
    have hev := getElem?_of_mapM_some hvs hg1 hv1
    exact ⟨⟨hj, hgj, evalIn_ok_of_toOption hev⟩, hgens _ (List.mem_of_getElem? hg1)⟩
  split at h
  · obtain ⟨rs, -, hrl⟩ := Option.map_eq_some_iff.mp h
    simp at hrl
  · rename_i hgl
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hlam⟩ := h
      obtain ⟨r, hr, hd0, hv⟩ := logLam_spec hatom hn hcE hterms hg (by simpa using hgl) ha hlam
      exact ⟨r, hr, logRules_isLog g _ r (by rw [hr]; exact List.mem_singleton_self r), hd0, hv⟩

/-- **`λ` of `buildIn`.** When the frontend stops at a dependent logarithm of `e`, on an open
interval `I` where `e` is regular, its `λ` comes with its one rule `log A = r + c`, and
`exp(d (log A − r)) = λ` on `I` where `λ` is regular. -/
theorem buildIn_lam [AlphaFits pα nc] (hatom : ∀ i, HasValue c (atom i) (ρ'.atom i))
    (hcE : ∀ κc E, cExpr κc = some E → ∀ s₀, E.Regular ρ s₀ →
      ∀ s, E.Regular ρ s ∧ HasValue c κc (E.val ρ s))
    {raw : List ((Bool × Expr) × Expr)} (hraw : ∀ r ∈ raw, ∀ s, r.2.val ρ s = r.1.2.val ρ' s)
    (hrawReg : ∀ r ∈ raw, ∀ s ∈ I, (Expr.ofGen (r.1.1, r.2)).Regular ρ s) {e : Expr}
    (he : ∀ s ∈ I, e.Regular ρ' s) {st : Stop} (h : buildIn atom cExpr raw e = .error st)
    {d : ℕ} {E : Expr} (hl : st.lam = some (d, E)) :
    ∃ r, st.rules = [r] ∧ r.1.1 = false ∧ 0 < d ∧ ∀ s ∈ I, E.Regular ρ s →
      Complex.exp (d * ((Expr.ofGen r.1).val ρ s - r.2.val ρ s)) = E.val ρ s := by
  unfold buildIn at h
  split at h
  · cases h
    simp at hl
  · rename_i gs hgs
    have hsound : ∀ g ∈ gs, g.Sound ρ ρ' I := by
      intro g hg
      obtain ⟨p, hp, hpg⟩ := mem_of_mapM_some hgs g hg
      simp only [Option.map_eq_some_iff] at hpg
      obtain ⟨r, hr, rfl⟩ := hpg
      obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.mp hr
      have hmem : (p, r) ∈ raw := by rw [hl]; simp
      refine ⟨fun s => hraw _ hmem s, fun s hsI => ?_, fun s hsI => hrawReg _ hmem s hsI⟩
      simpa [GenArg.expr] using generators_regular e [] (he s hsI) (by simp) p hp
    split at h
    · rename_i s hfold
      cases h
      rcases Built.foldlM_extend_error (I := I) hatom gs _ hsound
          ⟨rfl, fun s _ => derValues_x ρ' (hatom 0).alphaAt s, by simp⟩ hfold with h0 |
          ⟨b', ⟨hn, -, hgens⟩, g, hg, a, ha, hr⟩
      · rw [h0.2] at hl
        cases hl
      · exact Built.relation_lam hatom hn hcE hgens hg ha hr hl
    · split at h
      · rename_i s hs
        cases h
        rw [(evalIn_error_rules _ hs).2] at hl
        cases hl
      · cases h

end Relation

end SympyProofs.Calculus.RischExpLogFrontend
