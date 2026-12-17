module

public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Field

/-! The field of the constants with a new atom, and with a new radical, is right.

An identity that holds modulo `tⁿ − G` over the representatives holds at a number `β` with
`βⁿ = G` (`eval_eq_zero_of_dvd`), since `tⁿ − G` is monic and so divides over the representatives
what it divides over the field. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory

section Fold

/-- The value of a polynomial by Horner's rule on its coefficients. -/
theorem eval₂_eq_foldr {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] (φ : R →+* S)
    (x : S) (p : Hex.DensePoly R) :
    (toPolynomial p).eval₂ φ x = p.toArray.toList.foldr (fun c r => r * x + φ c) 0 := by
  have key : ∀ L : List R, (toPolynomial (Hex.DensePoly.ofCoeffs L.toArray)).eval₂ φ x =
      L.foldr (fun c r => r * x + φ c) 0 := by
    intro L
    induction L with
    | nil =>
      have h0 : toPolynomial (Hex.DensePoly.ofCoeffs (([] : List R).toArray)) = 0 := by
        ext i
        rw [coeff_toPolynomial, Hex.DensePoly.coeff_ofCoeffs, Polynomial.coeff_zero]
        rfl
      rw [h0, Polynomial.eval₂_zero]
      rfl
    | cons c L ih =>
      have h1 : toPolynomial (Hex.DensePoly.ofCoeffs (c :: L).toArray) =
          toPolynomial (Hex.DensePoly.ofCoeffs L.toArray) * Polynomial.X + Polynomial.C c := by
        ext i
        cases i with
        | zero => simp
        | succ i => simp
      rw [h1, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
        ih, List.foldr_cons]
  have hp : Hex.DensePoly.ofCoeffs p.toArray.toList.toArray = p := by
    apply Bridge.toPolynomial_injective
    ext i
    rw [coeff_toPolynomial, coeff_toPolynomial, Hex.DensePoly.coeff_ofCoeffs]
    rfl
  rw [← key, hp]

end Fold

section Embed

variable {Γ : Consts}

theorem toMvPolynomial_embed (c : RischExpLog.Poly Γ.m) :
    lastEquiv ℤ (HexMvPolyTheory.toMvPolynomial (embed (Γ := Γ) c)) =
      Polynomial.C (HexMvPolyTheory.toMvPolynomial c) := by
  rw [Poly.lastEquiv_toMvPolynomial, embed, Poly.toLast_ofLast, Bridge.recursiveMap_eq,
    toPolynomial_C, Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    HexMvPolyTheory.equiv_apply]

variable (Γ) in
/-- A polynomial in the independent constants among the representatives. -/
noncomputable def embedRep : RischExpLog.Poly Γ.m →+* RepRing Γ 0 :=
  (RepRing.mk Γ 0).comp (((lastEquiv ℤ).symm.toRingEquiv.toRingHom.comp Polynomial.C).comp
    (HexMvPolyTheory.equiv (cmp := lexArray)).toRingHom)

theorem embedRep_apply (c : RischExpLog.Poly Γ.m) :
    embedRep Γ c = (embed (Γ := Γ) c).val Γ := by
  refine congrArg (RepRing.mk Γ 0) ?_
  refine (AlgEquiv.symm_apply_eq (lastEquiv ℤ)).2 ?_
  rw [toMvPolynomial_embed]
  exact congrArg _ (HexMvPolyTheory.equiv_apply _)

/-- The value of a polynomial in the independent constants. -/
theorem polyAt_embed (v : Fin (Γ.vars 0) → ℂ) (c : RischExpLog.Poly Γ.m) :
    polyAt v (embed (Γ := Γ) c) = polyAt (fun i : Fin Γ.m => v i.castSucc) c := by
  rw [embed, polyAt_last, Poly.toLast_ofLast, toPolynomial_C, Polynomial.eval₂_C,
    polyAtHom_apply]

theorem repHom_val (p : RischExpLog.Poly (Γ.vars 0)) :
    K.repHom (p.val Γ) = (K.ofPoly p : K Γ 0) := by
  rw [← K.ofPolyHom_apply, ← K.repHom_comp_valHom, RingHom.comp_apply, K.valHom,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    HexMvPolyTheory.equiv_apply, Poly.val]

/-- **`evalMod` is the value modulo `M`**, when `θ` is over the representatives. -/
theorem evalMod_spec {M θ : Hex.DensePoly (K Γ 0)} {θ' : Polynomial (RepRing Γ 0)}
    (hθ : toPolynomial θ = θ'.map K.repHom) (q : RischExpLog.Poly (Γ.m + 1)) :
    toPolynomial M ∣ toPolynomial (evalMod M θ q) -
      (((toPolynomial (Poly.toLast q)).eval₂ (Polynomial.C.comp (embedRep Γ)) θ').map
        K.repHom) := by
  rw [eval₂_eq_foldr, evalMod, ← Array.foldr_toList]
  induction (Poly.toLast q).toArray.toList with
  | nil => simp [toPolynomial_zero]
  | cons c L ih =>
    simp only [List.foldr_cons]
    set r := L.foldr (fun c r => (r * θ + Hex.DensePoly.C (K.ofPoly (embed c))) % M) 0
    obtain ⟨d, hd⟩ := ih
    rw [toPolynomial_mod, toPolynomial_add, toPolynomial_mul, toPolynomial_C, hθ,
      Polynomial.map_add, Polynomial.map_mul, RingHom.comp_apply, Polynomial.map_C,
      embedRep_apply, repHom_val, EuclideanDomain.mod_eq_sub_mul_div]
    refine ⟨d * θ'.map K.repHom - (toPolynomial r * θ'.map K.repHom +
      Polynomial.C (K.ofPoly (embed c))) / toPolynomial M, ?_⟩
    linear_combination (θ'.map K.repHom) * hd

/-- **Identities modulo `tⁿ − G`** hold at a number `β` with `βⁿ = G`. -/
theorem eval_eq_zero_of_dvd {v : Fin (Γ.vars 0) → ℂ} (hv : AlphaAt Γ (n := 0) v) {n : ℕ}
    (hn : n ≠ 0) {G : RischExpLog.Poly (Γ.vars 0)} {β : ℂ} (hβ : β ^ n = polyAt v G)
    {P : Polynomial (RepRing Γ 0)}
    (h : toPolynomial (Hex.DensePoly.monomial n 1 - Hex.DensePoly.C (K.ofPoly (Γ := Γ) G)) ∣
      P.map K.repHom) : P.eval₂ (evalRep hv) β = 0 := by
  have hM : toPolynomial (Hex.DensePoly.monomial n 1 - Hex.DensePoly.C (K.ofPoly (Γ := Γ) G)) =
      (Polynomial.X ^ n - Polynomial.C (G.val Γ)).map K.repHom := by
    rw [toPolynomial_sub, toPolynomial_monomial, toPolynomial_C, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, repHom_val,
      Polynomial.X_pow_eq_monomial]
  rw [hM, Polynomial.map_dvd_map _ K.repHom_injective (Polynomial.monic_X_pow_sub_C _ hn)] at h
  obtain ⟨Q, rfl⟩ := h
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, evalRep_val, hβ, sub_self, zero_mul]

/-- The value at `β` of a polynomial in `θ`. -/
theorem eval₂_embedRep {v : Fin (Γ.vars 0) → ℂ} (hv : AlphaAt Γ (n := 0) v) (β : ℂ)
    (θ : Polynomial (RepRing Γ 0)) (Q : Hex.DensePoly (RischExpLog.Poly Γ.m)) :
    ((toPolynomial Q).eval₂ (Polynomial.C.comp (embedRep Γ)) θ).eval₂ (evalRep hv) β =
      (toPolynomial Q).eval₂ (polyAtHom fun i : Fin Γ.m => v i.castSucc)
        (θ.eval₂ (evalRep hv) β) := by
  rw [← Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  congr 1
  ext c
  simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, embedRep_apply,
    evalRep_val, polyAt_embed, polyAtHom_apply]

end Embed

namespace ConstField

variable {C : ConstField}

/-- A new variable `0` as a ring homomorphism. -/
noncomputable def liftPolyHom (m : ℕ) : RischExpLog.Poly m →+* RischExpLog.Poly (m + 1) where
  toFun := Poly.lift
  map_one' := HexMvPolyTheory.toMvPolynomial_injective (by simp [Poly.toMvPolynomial_lift])
  map_mul' _ _ := HexMvPolyTheory.toMvPolynomial_injective (by simp [Poly.toMvPolynomial_lift])
  map_zero' := HexMvPolyTheory.toMvPolynomial_injective (by simp [Poly.toMvPolynomial_lift])
  map_add' _ _ := HexMvPolyTheory.toMvPolynomial_injective (by simp [Poly.toMvPolynomial_lift])

/-- **A new atom** keeps the values. -/
theorem Valid.addAtom (hC : C.Valid) {a : Expr} (ha : a.hasX = false ∧ ∀ s, a.Regular s) :
    (C.addAtom a).Valid := by
  have ht : ∀ s, Fin.tail (n := C.Γ.vars 0) (α := fun _ => ℂ) ((C.addAtom a).point s) =
      C.point s := fun s => by
    funext i
    simp [Fin.tail, point, pointOf, names, ConstField.addAtom, List.getD_eq_getElem?_getD]
  have hp : ∀ s (q : RischExpLog.Poly (C.Γ.vars 0)),
      polyAt (m := C.Γ.vars 0 + 1) ((C.addAtom a).point s) (Poly.lift q) =
        polyAt (C.point s) q := fun s q =>
    (polyAt_lift (m := C.Γ.vars 0) _ q).trans (congrArg (polyAt · q) (ht s))
  refine ⟨by simp [ConstField.addAtom, Consts.push, hC.length], fun b hb => ?_, fun s => ?_,
    fun k hk => ?_, fun k hk s => ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact ha
    · exact hC.const b hb
  · have h1 := (alphaAt_zero_iff (Γ := C.Γ)).1 (hC.alpha s)
    refine (alphaAt_zero_iff (Γ := C.Γ.push)).2 ?_
    refine Eq.trans ?_ h1
    have h2 : toPolynomial C.Γ.push.p = (toPolynomial C.Γ.p).map (liftPolyHom C.Γ.m) :=
      Bridge.toPolynomial_ofCoeffs_map (liftPolyHom C.Γ.m) C.Γ.p
    rw [h2]
    refine (Polynomial.eval₂_map _ _ _).trans ?_
    have hlast : (C.addAtom a).point s (Fin.last C.Γ.push.m) = C.point s (Fin.last C.Γ.m) :=
      congrFun (ht s) (Fin.last C.Γ.m)
    rw [hlast]
    congr 1
    ext q
    change polyAt (m := C.Γ.m + 1) (fun i => (C.addAtom a).point s i.castSucc) (Poly.lift q) = _
    rw [polyAt_lift, polyAtHom_apply]
    refine congrArg (polyAt · q) (funext fun i => ?_)
    exact congrFun (ht s) i.castSucc
  · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    exact hC.keys_const k' hk'
  · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    have := hC.keys k' hk' s
    exact ⟨(hp s _).symm ▸ this.1, by
      change polyAt (m := C.Γ.vars 0 + 1) _ (Poly.lift _) /
        polyAt (m := C.Γ.vars 0 + 1) _ (Poly.lift _) = _
      rw [hp, hp]
      exact this.2⟩

/-- A fraction with the value of `α` put in has the same value. -/
theorem hasValue_substAlpha {Γ Γ' : Consts} (h : Γ.m = Γ'.m) {v : Fin (Γ.vars 0) → ℂ}
    {v' : Fin (Γ'.vars 0) → ℂ} (hv : AlphaAt Γ' (n := 0) v')
    (hvv : ∀ c : RischExpLog.Poly Γ.m, polyAt (fun i : Fin Γ'.m => v' i.castSucc) (Poly.cast h c) =
      polyAt (fun i : Fin Γ.m => v i.castSucc) c)
    {g : Frac Γ' 0} (hg : HasValue (n := 0) v' (K.mk g) (v (Fin.last Γ.m))) {a : Frac Γ 0} {z : ℂ}
    (ha : FracVal (n := 0) v a z) : HasValue (n := 0) v' (K.mk (substAlpha h g a)) z := by
  have key : ∀ q : RischExpLog.Poly (Γ.vars 0), HasValue (n := 0) v' (K.mk
      ((Poly.toLast q).toArray.foldr
        (fun c r => (r.mul g).add ⟨embed (Γ := Γ') (Poly.cast h c), Poly.C 1⟩) Frac.zero))
      (polyAt v q) := by
    intro q
    rw [polyAt_last, eval₂_eq_foldr, ← Array.foldr_toList]
    induction (Poly.toLast q).toArray.toList with
    | nil => exact hasValue_zero hv
    | cons c L ih =>
      simp only [List.foldr_cons]
      refine (ih.mul hg).add (((hasValue_mk hv (by simp)).congr ?_))
      rw [polyAt_embed, hvv]
      simp
  obtain ⟨h1, rfl⟩ := ha
  exact (key a.num).div (key a.den) h1

/-- `θ = t + k α` over the representatives. -/
noncomputable def thetaRep (Γ : Consts) (k : ℤ) : Polynomial (RepRing Γ 0) :=
  Polynomial.X + Polynomial.C ((k : RepRing Γ 0) *
    (Poly.X (Fin.last _) : RischExpLog.Poly (Γ.vars 0)).val Γ)

theorem toPolynomial_theta (Γ : Consts) (k : ℤ) :
    toPolynomial (Hex.DensePoly.ofCoeffs #[(k : K Γ 0) * K.alpha, 1]) =
      (thetaRep Γ k).map K.repHom := by
  rw [thetaRep, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_mul, map_intCast,
    repHom_val]
  change _ = Polynomial.X + Polynomial.C ((k : K Γ 0) * K.alpha)
  generalize (k : K Γ 0) * K.alpha = c
  ext i
  rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, Polynomial.coeff_C]

/-- **A new radical** with the algebraic constant `θ = b β + k α` keeps the values, and the
atoms. -/
theorem Valid.withRadical (hC : C.Valid) {key : Expr} {n : ℕ} (hn : n ≠ 0)
    (hkey : key.hasX = false ∧ ∀ s, key.Regular s) {f : Frac C.Γ 0}
    {b : RischExpLog.Poly C.Γ.m} (hb : f.den = embed (Γ := C.Γ) b) {k : ℤ}
    (hf : ∀ s, HasValue (n := 0) (C.point s) (K.mk f) (key.val s ^ n)) {C' : ConstField}
    (h : C.withRadical key n f b k = some C') : C'.Valid ∧ C'.A = C.A := by
  unfold ConstField.withRadical at h
  dsimp only at h
  split at h
  · cases h
  rename_i p u w hp
  split_ifs at h with hirr hcheck
  obtain ⟨hroot, hval, hbne, hgne, hkeys⟩ := hcheck
  set G := C.Γ.reduce (f.num * embed b ^ (n - 1))
  set g : Frac (Consts.ofCheck p hirr) 0 :=
    (Frac.ofPoly (Γ := Consts.ofCheck p hirr) (n := 0) (-w)).div
      (Frac.ofPoly (Γ := Consts.ofCheck p hirr) (n := 0) u)
  set M : Hex.DensePoly (K C.Γ 0) :=
    Hex.DensePoly.monomial n 1 - Hex.DensePoly.C (K.ofPoly G) with hM
  set θ : Hex.DensePoly (K C.Γ 0) := Hex.DensePoly.ofCoeffs #[(k : K C.Γ 0) * K.alpha, 1]
  set α' := Expr.addE (Expr.mulE (polyExpr C.A b) key) (Expr.scaleE k C.α)
  have hbA := polyNonzero_spec hC.mem_A hbne
  have hbc := polyExpr_const b hC.mem_A
  have hαc := hC.const C.α (List.mem_append_right _ (List.mem_singleton.2 rfl))
  have hα' : α'.hasX = false ∧ ∀ s, α'.Regular s :=
    ⟨Expr.hasX_addE (Expr.hasX_mulE hbc.1 hkey.1) (Expr.hasX_scaleE hαc.1), fun s =>
      Expr.regular_addE (Expr.regular_mulE (hbc.2 s) (hkey.2 s)) (Expr.regular_scaleE (hαc.2 s))⟩
  -- the numbers at `s`
  set B : ℝ → ℂ := fun s => polyAt (pointOf C.A s) b
  have hvα : ∀ s, α'.val s = B s * key.val s + k * C.α.val s := fun s => by
    rw [Expr.val_addE, Expr.val_mulE, val_polyExpr, Expr.val_scaleE, Rat.cast_intCast]
  have hpow : ∀ s, (B s * key.val s) ^ n = polyAt (C.point s) G := by
    intro s
    have hden : polyAt (C.point s) f.den = B s := by
      rw [hb, polyAt_embed, hC.point_castSucc]
    have h1 := (fracVal_of_hasValue (hf s) (by rw [hden]; exact hbA s)).2
    rw [hden, div_eq_iff (hbA s)] at h1
    rw [polyAt_eq_of_val_eq (hC.alpha s) (Consts.val_reduce _), polyAt_mul, polyAt_pow, h1,
      polyAt_embed, hC.point_castSucc, mul_pow]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.succ_sub_one, pow_succ (B s)]
    ring
  have hθval : ∀ s, (thetaRep C.Γ k).eval₂ (evalRep (hC.alpha s)) (B s * key.val s) =
      α'.val s := by
    intro s
    rw [thetaRep, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul,
      map_intCast, evalRep_val, polyAt_X, hvα]
    exact congrArg (fun x => _ + (k : ℂ) * x) (hC.point_last s)
  -- a point with the value of `θ` for the last variable
  have hpoint : ∀ s (q : RischExpLog.Poly (C.Γ.m + 1)) (v' : Fin (C.Γ.m + 1) → ℂ),
      (fun i : Fin C.Γ.m => v' i.castSucc) = pointOf C.A s → v' (Fin.last _) = α'.val s →
      polyAt v' q = ((toPolynomial (Poly.toLast q)).eval₂
        (Polynomial.C.comp (embedRep C.Γ)) (thetaRep C.Γ k)).eval₂ (evalRep (hC.alpha s))
          (B s * key.val s) := by
    intro s q v' h1 h2
    rw [polyAt_last, h1, h2, eval₂_embedRep, hθval, hC.point_castSucc]
  have hspec := fun q => evalMod_spec (M := M) (toPolynomial_theta C.Γ k) q
  generalize hCdef : (ConstField.mk (Consts.ofCheck p hirr) C.A α' _ : ConstField) = D at h hkeys
  simp only [Option.some.injEq] at h
  subst h
  have hA : D.A = C.A := by rw [← hCdef]
  refine ⟨?_, hA⟩
  subst hCdef
  set D : ConstField := ⟨Consts.ofCheck p hirr, C.A, α', _⟩ with hD
  have hlen : D.A.length = D.Γ.m := hC.length
  have hcast : ∀ s, (fun i : Fin C.Γ.m => D.point s i.castSucc) = pointOf C.A s := fun s => by
    funext i
    simp only [point, names, pointOf, Fin.val_castSucc, hD]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hC.length]; exact i.isLt),
      List.getD_eq_getElem?_getD]
  have hlast : ∀ s, D.point s (Fin.last C.Γ.m) = α'.val s := fun s => by
    simp [point, names, pointOf, List.getD_eq_getElem?_getD, hC.length, hD]
  have hzero : ∀ {q : Hex.DensePoly (K C.Γ 0)}, q.size = 0 → toPolynomial q = 0 := fun {q} hq => by
    ext i
    rw [coeff_toPolynomial, Hex.DensePoly.coeff_eq_zero_of_size_le q (by omega),
      Polynomial.coeff_zero]
    rfl
  have halpha : ∀ s, AlphaAt D.Γ (n := 0) (D.point s) := by
    intro s
    refine (hpoint s (Poly.ofLast p) (D.point s) (hcast s) (hlast s)).trans ?_
    refine eval_eq_zero_of_dvd (hC.alpha s) hn (hpow s) ?_
    have := hspec (Poly.ofLast p)
    rw [hzero hroot, zero_sub, dvd_neg] at this
    exact this
  have hconst : ∀ b ∈ D.names, b.hasX = false ∧ ∀ s, b.Regular s := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hC.mem_A e he
    · rw [List.mem_singleton.1 he]
      exact hα'
  have hgval : ∀ s, HasValue (n := 0) (D.point s) (K.mk g) (C.α.val s) := by
    intro s
    have hg0 : polyAt (D.point s) g.den ≠ 0 := polyNonzero_spec hconst hgne s
    refine (hasValue_mk (halpha s) hg0).congr ((div_eq_iff hg0).2 ?_)
    have h1 := hpoint s g.num (D.point s) (hcast s) (hlast s)
    have h2 := hpoint s g.den (D.point s) (hcast s) (hlast s)
    refine h1.trans (Eq.trans ?_ (congrArg (C.α.val s * ·) h2.symm))
    set P := fun q : RischExpLog.Poly (C.Γ.m + 1) => (toPolynomial (Poly.toLast q)).eval₂
      (Polynomial.C.comp (embedRep C.Γ)) (thetaRep C.Γ k)
    set a : RepRing C.Γ 0 := (Poly.X (Fin.last _) : RischExpLog.Poly (C.Γ.vars 0)).val C.Γ
    have h3 : (P g.num - Polynomial.C a * P g.den).eval₂ (evalRep (hC.alpha s))
        (B s * key.val s) = 0 := by
      refine eval_eq_zero_of_dvd (hC.alpha s) hn (hpow s) ?_
      have h4 := hzero hval
      rw [toPolynomial_mod, EuclideanDomain.mod_eq_zero, toPolynomial_sub (evalMod M θ g.num),
        toPolynomial_mul, toPolynomial_C] at h4
      obtain ⟨d, hd⟩ := h4
      obtain ⟨d1, hd1⟩ := hspec g.num
      obtain ⟨d2, hd2⟩ := hspec g.den
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, repHom_val]
      change _ ∣ (P g.num).map _ - Polynomial.C (K.alpha) * (P g.den).map _
      refine ⟨d - d1 + Polynomial.C K.alpha * d2, ?_⟩
      linear_combination hd - hd1 + Polynomial.C K.alpha * hd2
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, evalRep_val, polyAt_X,
      sub_eq_zero] at h3
    exact h3.trans (congrArg (· * _) (hC.point_last s))
  refine ⟨hlen, hconst, halpha, fun q hq => ?_, fun q hq s => ?_⟩
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact hkey
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact hC.keys_const q' hq'
  have hq0 : polyAt (D.point s) q.2.den ≠ 0 :=
    polyNonzero_spec hconst (List.all_eq_true.1 hkeys q hq) s
  refine fracVal_of_hasValue ?_ hq0
  rcases List.mem_cons.1 hq with rfl | hq
  · have hbv : HasValue (n := 0) (D.point s) (K.ofPoly (Γ := D.Γ) (embed (Γ := D.Γ) b)) (B s) := by
      refine (hasValue_ofPoly (halpha s) _).congr ?_
      exact (polyAt_embed (Γ := D.Γ) _ b).trans (congrArg (polyAt · b) (hcast s))
    have hX : HasValue (n := 0) (D.point s)
        (K.ofPoly (Γ := D.Γ) (Poly.X (Fin.last _))) (α'.val s) :=
      (hasValue_ofPoly (halpha s) _).congr ((polyAt_X _).trans (hlast s))
    refine ((hX.sub ((hasValue_intCast (halpha s) k).mul (hgval s))).div hbv (hbA s)).congr ?_
    rw [hvα, add_sub_cancel_right, mul_div_cancel_left₀ _ (hbA s)]
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    refine hasValue_substAlpha (Γ := C.Γ) (Γ' := D.Γ) rfl (v := C.point s) (halpha s)
      (fun c => ?_) ((hgval s).congr (hC.point_last s).symm) (hC.keys q' hq' s)
    exact congrArg (polyAt · c) ((hcast s).trans (hC.point_castSucc s).symm)

theorem regular_radicalKey {a : Expr} {n : ℕ} (h : ∀ s, (Expr.log a).Regular s) (s : ℝ) :
    (Expr.radicalKey a n).Regular s :=
  ⟨trivial, h s⟩

/-- **A new radical** keeps the values, and the atoms. -/
theorem Valid.addRadical (hC : C.Valid) {a : Expr} {n : ℕ} (hn : n ≠ 0)
    (ha : a.hasX = false ∧ ∀ s, (Expr.log a).Regular s) {f : Frac C.Γ 0}
    (hf : C.constF a = some f) {C' : ConstField} (h : C.addRadical a n f = some C') :
    C'.Valid ∧ C'.A = C.A := by
  have hkey : (Expr.radicalKey a n).hasX = false ∧ ∀ s, (Expr.radicalKey a n).Regular s :=
    ⟨by simpa [Expr.radicalKey, Expr.hasX] using ha.1, regular_radicalKey ha.2⟩
  have hval : ∀ s, (Expr.radicalKey a n).val s ^ n = a.val s := fun s => by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [Expr.radicalKey, Expr.val, ← Complex.exp_nat_mul]
    push_cast
    rw [← mul_assoc, mul_one_div_cancel hn', one_mul, Complex.exp_log (ha.2 s).2.ne_zero]
  have hfv : ∀ s, HasValue (n := 0) (C.point s) (K.mk f) ((Expr.radicalKey a n).val s ^ n) :=
    fun s => (constF_hasValue hC a hf (ha.2 s).1).congr (hval s).symm
  unfold ConstField.addRadical at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · cases h
    subst h1
    refine ⟨⟨hC.length, hC.const, hC.alpha, fun k hk => ?_, fun k hk s => ?_⟩, rfl⟩ <;>
      rcases List.mem_cons.1 hk with rfl | hk
    · exact hkey
    · exact hC.keys_const k hk
    · exact fracVal_of_hasValue ((hfv s).congr (pow_one _)) (polyNonzero_spec hC.const h2 s)
    · exact hC.keys k hk s
  all_goals
    obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
    refine hC.withRadical hn hkey ?_ hfv hk
    have hsz : (Poly.toLast f.den).size ≤ 1 := Poly.size_toLast_le (by omega)
    apply Poly.toLast_injective
    rw [embed, Poly.toLast_ofLast]
    apply Bridge.toPolynomial_injective
    ext i : 2
    rw [coeff_toPolynomial, toPolynomial_C, Polynomial.coeff_C]
    split_ifs with hi
    · rw [hi]
    · exact Hex.DensePoly.coeff_eq_zero_of_size_le _ (by omega)

end ConstField

end SympyProofs.Calculus.RischExpLogDecide
