module

public import SympyProofs.Calculus.RischExpLog.LogStep.Program
public import SympyProofs.Calculus.RischExpLog.Elementary.Proof
public import SympyProofs.Calculus.RischExpLog.Special.Proof

/-! The shape rows and the check of the logarithm arguments at a step `F(θ)` are correct.

* For `θ′` of degree at most `1`, `D a = κ a + r` with `κ ∈ F` and `deg r < deg a`, so a
  logarithmic derivative `D z / z` is `κ + R / E` with `deg R < deg E`. At an irreducible `P` it is
  `e D P / P` up to an integral term: integral when `P ∣ D P`, with at most a simple pole when `P`
  is normal. So `x d` is a polynomial when every normal irreducible factor of the denominator of `x`
  divides `d`, and its degree is at most `deg d`.
* The squarefree part of the normal part of `M` has as roots exactly the roots of `M` other than
  `0` for `θ = exp u`, each once, so it is such a `d`. Then the shape rows hold at every logarithmic
  derivative, and where they hold, `Σᵢ cᵢ gᵢ = (Σᵢ cᵢ Qᵢ) / d`.
* In an admissible tower, `w − Σₖ cₖ ℓₖ′/ℓₖ = D u` for a well-formed problem. When `w` and the
  `ℓₖ′/ℓₖ` have at most simple normal poles, `u` has none, so neither has `D u`, and the check of
  the logarithm arguments passes. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Abstract

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]

/-- For `θ′` of degree at most `1`, `D a − κ a` has degree below `deg a` for some `κ ∈ F`. -/
theorem exists_delta_sub_lt (D : Derivation ℤ F F) {t : F[X]} (ht : t.natDegree ≤ 1)
    {a : F[X]} (ha : a ≠ 0) : ∃ κ : F, (polyDelta D t a - C κ * a).degree < a.degree := by
  have hle : (polyDelta D t a).natDegree ≤ a.natDegree := by
    rw [polyDelta_apply]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [coeff_coeffDer, coeff_eq_zero_of_natDegree_lt hi, map_zero]
    · rcases Nat.eq_zero_or_pos a.natDegree with h0 | hpos
      · rw [derivative_of_natDegree_zero h0, zero_mul, natDegree_zero]
        exact Nat.zero_le _
      · refine natDegree_mul_le.trans ?_
        have := natDegree_derivative_le a
        omega
  refine ⟨(polyDelta D t a).coeff a.natDegree / a.leadingCoeff, ?_⟩
  rw [degree_eq_natDegree ha, degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_sub, coeff_C_mul]
  rcases hj.eq_or_lt with rfl | hlt
  · rw [← leadingCoeff, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr ha), sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (hle.trans_lt hlt), coeff_eq_zero_of_natDegree_lt hlt,
      mul_zero, sub_zero]

/-- For `θ′` of degree at most `1`, a logarithmic derivative is `κ + R / E` with `κ ∈ F` and
`deg R < deg E`. -/
theorem isLogDeriv_eq_proper (D : Derivation ℤ F F) {t : F[X]} (ht : t.natDegree ≤ 1) {x : L}
    (hx : IsLogDeriv (stepDer D (algebraMap F[X] L t)) x) :
    ∃ (κ : F) (R E : F[X]), E ≠ 0 ∧ R.degree < E.degree ∧
      x = algebraMap F[X] L (C κ) + algebraMap F[X] L R / algebraMap F[X] L E := by
  obtain ⟨z, hz, hDz⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := exists_div (A := F[X]) z
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hz
  obtain ⟨κa, hκa⟩ := exists_delta_sub_lt D ht ha
  obtain ⟨κb, hκb⟩ := exists_delta_sub_lt D ht hb
  set ra := polyDelta D t a - C κa * a with hra
  set rb := polyDelta D t b - C κb * b with hrb
  refine ⟨κa - κb, ra * b - rb * a, a * b, mul_ne_zero ha hb, ?_, ?_⟩
  · have h1 : (ra * b).degree < (a * b).degree := by
      rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hb) hκa
    have h2 : (rb * a).degree < (a * b).degree := by
      rw [degree_mul, degree_mul, add_comm a.degree]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr ha) hκb
    exact (degree_sub_le _ _).trans_lt (max_lt h1 h2)
  · have haL := algebraMap_ne_zero (A := F[X]) (F := L) ha
    have hbL := algebraMap_ne_zero (A := F[X]) (F := L) hb
    have hzL : algebraMap F[X] L a / algebraMap F[X] L b ≠ 0 := div_ne_zero haL hbL
    rw [show x = stepDer D (algebraMap F[X] L t) (algebraMap F[X] L a / algebraMap F[X] L b) /
        (algebraMap F[X] L a / algebraMap F[X] L b) by rw [hDz, mul_div_cancel_right₀ _ hzL],
      logDer_div _ haL hbL, stepDer_algebraMap_delta, stepDer_algebraMap_delta,
      show polyDelta D t a = C κa * a + ra by rw [hra]; ring,
      show polyDelta D t b = C κb * b + rb by rw [hrb]; ring]
    simp only [map_add, map_mul, map_sub]
    field_simp
    ring

/-- A logarithmic derivative `x` with denominator `M`: when every normal irreducible factor of `M`
divides `d`, `x d` is a polynomial. At an irreducible `P`, `x − e D P / P` is integral, and
`D P / P` is a polynomial when `P ∣ D P`. -/
theorem isLogDeriv_mul_eq (D : Derivation ℤ F F) (t : F[X]) {x : L}
    (hx : IsLogDeriv (stepDer D (algebraMap F[X] L t)) x) {M N d : F[X]}
    (hxM : x = algebraMap F[X] L N / algebraMap F[X] L M)
    (hMd : ∀ P : F[X], Irreducible P → P ∣ M → ¬ P ∣ polyDelta D t P → P ∣ d) :
    ∃ p : F[X], x * algebraMap F[X] L d = algebraMap F[X] L p := by
  apply exists_eq_algebraMap
  intro P hP
  have hD : ∀ p, stepDer D (algebraMap F[X] L t) (algebraMap F[X] L p) =
      algebraMap F[X] L (polyDelta D t p) := stepDer_algebraMap_delta D t
  obtain ⟨z, hz, hDz⟩ := hx
  have hxz : x = stepDer D (algebraMap F[X] L t) z / z := by
    rw [hDz, mul_div_cancel_right₀ _ hz]
  obtain ⟨e, he⟩ := exists_logDer_sub hD hP z
  rw [← hxz] at he
  have hPL : algebraMap F[X] L P ≠ 0 := algebraMap_ne_zero hP.ne_zero
  have hdI := integralAt_algebraMap (L := L) hP.prime d
  have heI := integralAt_intCast (L := L) hP.prime e
  by_cases hn : P ∣ polyDelta D t P
  · obtain ⟨q, hq⟩ := hn
    have hxe : x = (x - e * (stepDer D (algebraMap F[X] L t) (algebraMap F[X] L P) /
        algebraMap F[X] L P)) + e * algebraMap F[X] L q := by
      rw [hD, hq, map_mul]
      field_simp
      ring
    rw [hxe]
    exact (he.add hP.prime (heI.mul hP.prime (integralAt_algebraMap hP.prime q))).mul hP.prime
      hdI
  · by_cases hPM : P ∣ M
    · obtain ⟨d', hd'⟩ := hMd P hP hPM hn
      have hxe : x * algebraMap F[X] L d = (x - e * (stepDer D (algebraMap F[X] L t)
          (algebraMap F[X] L P) / algebraMap F[X] L P)) * algebraMap F[X] L d +
            e * (algebraMap F[X] L (polyDelta D t P) * algebraMap F[X] L d') := by
        rw [hD, hd', map_mul]
        field_simp
        ring
      rw [hxe]
      exact (he.mul hP.prime hdI).add hP.prime (heI.mul hP.prime
        ((integralAt_algebraMap hP.prime _).mul hP.prime (integralAt_algebraMap hP.prime d')))
    · have hxI : IntegralAt P x := ⟨N, M, hPM, hxM⟩
      exact hxI.mul hP.prime hdI

/-- If `(κ + R / E) d` is a polynomial `p` with `deg R < deg E`, then `deg p ≤ deg d`. -/
theorem natDegree_le_of_proper {κ : F} {R E d p : F[X]} (hE : E ≠ 0) (hdeg : R.degree < E.degree)
    (h : (algebraMap F[X] L (C κ) + algebraMap F[X] L R / algebraMap F[X] L E) *
      algebraMap F[X] L d = algebraMap F[X] L p) : p.natDegree ≤ d.natDegree := by
  have hEL := algebraMap_ne_zero (A := F[X]) (F := L) hE
  have h' : (p - C κ * d) * E = R * d := IsFractionRing.injective F[X] L (by
    rw [map_mul, map_sub, map_mul, map_mul, ← h]
    field_simp
    ring)
  by_cases hq : p - C κ * d = 0
  · rw [sub_eq_zero.mp hq]
    exact natDegree_C_mul_le _ _
  · have hR : R ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h'
      exact mul_ne_zero hq hE h'
    have hd : d ≠ 0 := by
      rintro rfl
      rw [mul_zero, mul_zero, sub_zero] at h'
      exact mul_ne_zero (by simpa using hq) hE h'
    have h1 := congrArg natDegree h'
    rw [natDegree_mul hq hE, natDegree_mul hR hd] at h1
    have h2 : R.natDegree < E.natDegree := natDegree_lt_natDegree hR hdeg
    have h3 : (p - C κ * d).natDegree < d.natDegree := by omega
    calc p.natDegree = (p - C κ * d + C κ * d).natDegree := by rw [sub_add_cancel]
      _ ≤ max (p - C κ * d).natDegree (C κ * d).natDegree := natDegree_add_le _ _
      _ ≤ d.natDegree := max_le h3.le (natDegree_C_mul_le _ _)

/-- A logarithmic derivative with denominator `M`, for `θ′` of degree at most `1`: when every
normal irreducible factor of `M` divides `d`, `x d` is a polynomial of degree at most `deg d`. -/
theorem isLogDeriv_shape (D : Derivation ℤ F F) {t : F[X]} (ht : t.natDegree ≤ 1) {x : L}
    (hx : IsLogDeriv (stepDer D (algebraMap F[X] L t)) x) {M N d : F[X]}
    (hxM : x = algebraMap F[X] L N / algebraMap F[X] L M)
    (hMd : ∀ P : F[X], Irreducible P → P ∣ M → ¬ P ∣ polyDelta D t P → P ∣ d) :
    ∃ p : F[X], x * algebraMap F[X] L d = algebraMap F[X] L p ∧ p.natDegree ≤ d.natDegree := by
  obtain ⟨p, hp⟩ := isLogDeriv_mul_eq D t hx hxM hMd
  obtain ⟨κ, R, E, hE, hdeg, hxe⟩ := isLogDeriv_eq_proper D ht hx
  exact ⟨p, hp, natDegree_le_of_proper hE hdeg (by rw [← hxe]; exact hp)⟩

/-- An element `x` with `x d` a polynomial, for a squarefree `d`, has at most simple poles. -/
theorem integralAt_mul_of_mul_eq {x : L} {d Q : F[X]} (hd : Squarefree d)
    (h : x * algebraMap F[X] L d = algebraMap F[X] L Q) {P : F[X]} (hP : Irreducible P) :
    IntegralAt P (algebraMap F[X] L P * x) := by
  have hdL := algebraMap_ne_zero (A := F[X]) (F := L) hd.ne_zero
  have hx : x = algebraMap F[X] L Q / algebraMap F[X] L d := by
    rw [← h, mul_div_cancel_right₀ _ hdL]
  by_cases hPd : P ∣ d
  · obtain ⟨d', rfl⟩ := hPd
    have hd' : ¬ P ∣ d' := fun ⟨e, he⟩ => hP.not_isUnit (hd P ⟨e, by rw [he, mul_assoc]⟩)
    have hPL := algebraMap_ne_zero (A := F[X]) (F := L) hP.ne_zero
    refine ⟨Q, d', hd', ?_⟩
    rw [hx, map_mul]
    field_simp
  · exact (integralAt_algebraMap hP.prime P).mul hP.prime ⟨Q, d, hPd, hx⟩

end Abstract

section Shape

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

open Hex

/-- The squarefree part of a nonzero polynomial is nonzero and divides it. -/
theorem sqfPart_parts {f : DensePoly (K R (nc + n))} (hf : f ≠ 0) :
    sqfPart f ≠ 0 ∧ Bridge.toPolynomial (sqfPart f) ∣ Bridge.toPolynomial f :=
  have hg0 := gcd_ne_zero_left (q := f.derivative) hf
  have hgd := toPolynomial_gcd_dvd_left f f.derivative
  ⟨div_ne_zero_of_dvd hf hg0 hgd, toPolynomial_div_dvd hg0 hgd⟩

/-- The squarefree part has each root once. -/
theorem mult_polyVal_sqfPart [CharZero (Model k n)] {f : DensePoly (K R (nc + n))} (hf : f ≠ 0)
    (t : AlgebraicClosure (Model k n)) :
    mult t (polyVal k (sqfPart f)) = if 1 ≤ mult t (polyVal k f) then 1 else 0 := by
  have hg0 := gcd_ne_zero_left (q := f.derivative) hf
  have hgd := toPolynomial_gcd_dvd_left f f.derivative
  unfold sqfPart
  rw [mult_polyVal_div k hf hg0 hgd, mult_polyVal_gcd_derivative k hf]
  split_ifs <;> omega

theorem normalPart_dvd {M : DensePoly (K R (nc + n))} (hM : M ≠ 0) :
    Bridge.toPolynomial (normalPart m M) ∣ Bridge.toPolynomial M :=
  ⟨Bridge.toPolynomial (DensePoly.monomial (specialOrder m M) 1), by
    rw [← Bridge.toPolynomial_mul]
    exact congrArg Bridge.toPolynomial (divTheta_mul_monomial (specialOrder_low m hM)).symm⟩

/-- The parts of the shape: the common denominator `M` and `d` are nonzero, `d ∣ M`, and
`S = M / d` is nonzero with `d S = M`. -/
theorem stepShape_parts (gs : List (K R (nc + (n + 1)))) :
    commonDen gs ≠ 0 ∧ (stepShape m gs).d ≠ 0 ∧ commonDen gs / (stepShape m gs).d ≠ 0 ∧
      polyVal k (stepShape m gs).d * polyVal k (commonDen gs / (stepShape m gs).d) =
        polyVal k (commonDen gs) := by
  have hM := commonDen_ne_zero gs
  have hE := normalPart_ne_zero m hM
  obtain ⟨hd, hdE⟩ := sqfPart_parts hE
  have hdM := hdE.trans (normalPart_dvd m hM)
  exact ⟨hM, hd, div_ne_zero_of_dvd hM hd hdM, polyVal_mul_div k hd hdM⟩

/-- Each `g` is `P / M` over the common denominator, with `P = N (M / D)` for `g = N / D`. -/
theorem val_eq_common {gs : List (K R (nc + (n + 1)))} {g : K R (nc + (n + 1))} (hg : g ∈ gs) :
    K.val k g = algebraMap (Model k n)[X] (Model k (n + 1))
        (polyVal k ((K.split g).1 * (commonDen gs / (K.split g).2))) /
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (commonDen gs)) := by
  have hD := split_snd_ne_zero g
  have hM := commonDen_ne_zero gs
  have hdvd := (commonDen_spec gs).2 g hg
  have hq := div_ne_zero_of_dvd hM hD hdvd
  have h := polyVal_mul_div k hD hdvd
  have hDL := algebraMap_ne_zero (A := (Model k n)[X]) (F := Model k (n + 1))
    (polyVal_ne_zero k hD)
  have hqL := algebraMap_ne_zero (A := (Model k n)[X]) (F := Model k (n + 1))
    (polyVal_ne_zero k hq)
  rw [val_eq_split, ← h, polyVal_mul, map_mul, map_mul]
  field_simp

/-- Division with remainder, read in the model. -/
theorem polyVal_div_add_mod (P S : DensePoly (K R (nc + n))) :
    polyVal k (P / S) * polyVal k S + polyVal k (P % S) = polyVal k P := by
  rw [← polyVal_mul, ← polyVal_add]
  exact congrArg (polyVal k) (Bridge.field_divMod_spec P S)

/-- A combination with constant coefficients of polynomials, read in `F(θ)`. -/
theorem alg_listDot_C (cs : List k) (ps : List (Model k n)[X]) :
    listDot (cs.map (algebraMap k (Model k (n + 1))))
        (ps.map (algebraMap (Model k n)[X] (Model k (n + 1)))) =
      algebraMap (Model k n)[X] (Model k (n + 1))
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ps) := by
  rw [← listDot_map, List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => algebraMap_const k c

theorem listDot_alg_map {α : Type} (cs : List k) (l : List α) (f : α → (Model k n)[X]) :
    listDot (cs.map (algebraMap k (Model k (n + 1))))
        (l.map fun a => algebraMap (Model k n)[X] (Model k (n + 1)) (f a)) =
      algebraMap (Model k n)[X] (Model k (n + 1))
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (l.map f)) := by
  rw [← alg_listDot_C, List.map_map]
  rfl

/-- `Σᵢ cᵢ gᵢ` over the common denominator: `(S Σᵢ cᵢ Qᵢ + Σᵢ cᵢ Rᵢ) / M`. -/
theorem stepShape_combo (gs : List (K R (nc + (n + 1)))) (cs : List k) :
    listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k)) =
      algebraMap (Model k n)[X] (Model k (n + 1))
          (polyVal k (commonDen gs / (stepShape m gs).d) *
              listDot (cs.map fun c => C (algebraMap k (Model k n) c))
                ((stepShape m gs).quots.map (polyVal k)) +
            listDot (cs.map fun c => C (algebraMap k (Model k n) c))
              ((stepShape m gs).rems.map (polyVal k))) /
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (commonDen gs)) := by
  have hval : gs.map (K.val k) = gs.map fun g => algebraMap (Model k n)[X] (Model k (n + 1))
      (polyVal k ((K.split g).1 * (commonDen gs / (K.split g).2) /
          (commonDen gs / (stepShape m gs).d)) *
        polyVal k (commonDen gs / (stepShape m gs).d) +
      polyVal k ((K.split g).1 * (commonDen gs / (K.split g).2) %
          (commonDen gs / (stepShape m gs).d))) /
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (commonDen gs)) := by
    refine List.map_congr_left fun g hg => ?_
    rw [val_eq_common k hg, polyVal_div_add_mod]
  rw [hval, listDot_div', listDot_alg_map, listDot_map_add, listDot_map_mul_left, mul_comm]
  simp only [stepShape, List.map_map, Function.comp_def]
  rfl

/-- The shape rows hold at `c` exactly when `Σᵢ cᵢ Rᵢ = 0` and `deg Σᵢ cᵢ Qᵢ ≤ deg d`. -/
theorem shape_rows_iff (sh : Shape R (nc + n)) (cs : List k) (hr : cs.length = sh.rems.length)
    (hq : cs.length = sh.quots.length) :
    (∀ row ∈ sh.rows, listDot (row.map (algebraMap (K R nc) k)) cs = 0) ↔
      listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (sh.rems.map (polyVal k)) = 0 ∧
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c))
          (sh.quots.map (polyVal k))).natDegree ≤ sh.d.size - 1 := by
  rw [Shape.rows, List.forall_mem_append, ← polyRows_spec k _ cs hr, ← topRows_spec k _ _ cs hq,
    natDegree_le_iff_coeff_eq_zero]

theorem stepShape_rems_length (gs : List (K R (nc + (n + 1)))) :
    (stepShape m gs).rems.length = gs.length := by
  simp [stepShape]

theorem stepShape_quots_length (gs : List (K R (nc + (n + 1)))) :
    (stepShape m gs).quots.length = gs.length := by
  simp [stepShape]

theorem stepShape_rows_length (gs : List (K R (nc + (n + 1)))) :
    ∀ row ∈ (stepShape m gs).rows (nc := nc), row.length = gs.length := by
  intro row hrow
  rcases List.mem_append.mp hrow with h | h
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
    rw [constRows_length n _ row h, List.length_map, stepShape_rems_length]
  · rw [topRows_length _ _ row h, stepShape_quots_length]

/-- Every normal irreducible factor of the common denominator divides `d`: its roots are not `0`
for `θ = exp u`, so they are roots of the normal part, and simple roots of its squarefree part. -/
theorem dvd_stepShape_d [CharZero R] (gs : List (K R (nc + (n + 1)))) {P : (Model k n)[X]}
    (hP : Irreducible P) (hPM : P ∣ polyVal k (commonDen gs))
    (hn : ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) P) :
    P ∣ polyVal k (stepShape m gs).d := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  obtain ⟨β, hβ⟩ := exists_root_closure hP
  have hM := commonDen_ne_zero gs
  have hE := normalPart_ne_zero m hM
  have h1 : 1 ≤ mult β (polyVal k (commonDen gs)) := one_le_mult hβ (polyVal_ne_zero k hM) hPM
  have hsp : specialOrder m (commonDen gs) = 0 ∨ β ≠ 0 := by
    cases m with
    | prim w₀ => exact Or.inl rfl
    | hexp w₀ => exact Or.inr (root_ne_zero_of_normal_hexp k v hP hn hβ)
  have hd := (sqfPart_parts hE).1
  have h2 : mult β (polyVal k (sqfPart (normalPart m (commonDen gs)))) = 1 := by
    rw [mult_polyVal_sqfPart k hE, mult_normalPart k m hM hsp, ite_eq_left_iff.mpr]
    exact fun h => absurd h1 h
  change P ∣ polyVal k (sqfPart (normalPart m (commonDen gs)))
  simpa using (pow_dvd_iff_le_mult hP hβ (polyVal_ne_zero k hd) 1).mpr h2.ge

omit [Algebra (K R nc) k] in
/-- A combination with constant coefficients of polynomials of degree below `deg S`. -/
theorem degree_listDot_C_lt (cs : List k) (ps : List (Model k n)[X]) {S : (Model k n)[X]}
    (hS : S ≠ 0) (h : ∀ p ∈ ps, p.degree < S.degree) :
    (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ps).degree < S.degree := by
  rw [degree_eq_natDegree hS, degree_lt_iff_coeff_zero]
  intro j hj
  have hz : ps.map (·.coeff j) = ps.map fun _ => (0 : Model k n) := by
    refine List.map_congr_left fun p hp => ?_
    have := h p hp
    rw [degree_eq_natDegree hS, degree_lt_iff_coeff_zero] at this
    exact this j hj
  rw [coeff_listDot_C, hz, listDot_map_zero]

theorem natDegree_polyVal_deriv_le (m : Monomial (K R (nc + n))) :
    (polyVal k m.deriv).natDegree ≤ 1 := by
  cases m with
  | prim w₀ =>
    change (polyVal k (DensePoly.C w₀)).natDegree ≤ 1
    rw [polyVal_C, natDegree_C]
    exact zero_le_one
  | hexp w₀ =>
    change (polyVal k (DensePoly.monomial 1 w₀)).natDegree ≤ 1
    rw [polyVal_monomial]
    exact natDegree_monomial_le _

/-- Where the shape rows hold, `Σᵢ cᵢ gᵢ = (Σᵢ cᵢ Qᵢ) / d` with `deg Σᵢ cᵢ Qᵢ ≤ deg d`. -/
theorem stepShape_of_rows (gs : List (K R (nc + (n + 1)))) (cs : List k)
    (hcs : cs.length = gs.length)
    (hrows : ∀ row ∈ (stepShape m gs).rows (nc := nc), listDot (row.map (algebraMap (K R nc) k))
        cs = 0) :
    listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k)) *
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (stepShape m gs).d) =
      algebraMap (Model k n)[X] (Model k (n + 1))
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c))
          ((stepShape m gs).quots.map (polyVal k))) ∧
    (listDot (cs.map fun c => C (algebraMap k (Model k n) c))
      ((stepShape m gs).quots.map (polyVal k))).natDegree ≤
        (polyVal k (stepShape m gs).d).natDegree := by
  obtain ⟨hR, hQ⟩ := (shape_rows_iff k _ cs (by rw [stepShape_rems_length]; exact hcs)
    (by rw [stepShape_quots_length]; exact hcs)).mp hrows
  obtain ⟨-, hd, hS, hdS⟩ := stepShape_parts k m gs
  refine ⟨?_, by rw [natDegree_polyVal]; exact hQ⟩
  have hdL := algebraMap_ne_zero (A := (Model k n)[X]) (F := Model k (n + 1))
    (polyVal_ne_zero k hd)
  have hSL := algebraMap_ne_zero (A := (Model k n)[X]) (F := Model k (n + 1))
    (polyVal_ne_zero k hS)
  rw [stepShape_combo k m, hR, add_zero, ← hdS, map_mul, map_mul]
  field_simp

/-- Every logarithmic derivative meets the shape rows: `x d` is a polynomial `p` of degree at most
`deg d`, so `S Σᵢ cᵢ Qᵢ + Σᵢ cᵢ Rᵢ = S p`, and the remainder is `0` by degree. -/
theorem stepShape_rows_of_isLogDeriv [CharZero R] (gs : List (K R (nc + (n + 1)))) (cs : List k)
    (hcs : cs.length = gs.length)
    (h : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
      (listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k)))) :
    ∀ row ∈ (stepShape m gs).rows (nc := nc), listDot (row.map (algebraMap (K R nc) k)) cs = 0 := by
  obtain ⟨hM, hd, hS, hdS⟩ := stepShape_parts k m gs
  have hcombo := stepShape_combo k m gs cs
  rw [modelDer_tower v m k] at h
  obtain ⟨p, hp, hpdeg⟩ := isLogDeriv_shape _ (natDegree_polyVal_deriv_le k m) h hcombo
    fun P hP hPM hn => dvd_stepShape_d k v m gs hP hPM hn
  set Qc := listDot (cs.map fun c => C (algebraMap k (Model k n) c))
    ((stepShape m gs).quots.map (polyVal k))
  set Rc := listDot (cs.map fun c => C (algebraMap k (Model k n) c))
    ((stepShape m gs).rems.map (polyVal k))
  set S := polyVal k (commonDen gs / (stepShape m gs).d)
  have hdL := algebraMap_ne_zero (A := (Model k n)[X]) (F := Model k (n + 1))
    (polyVal_ne_zero k hd)
  have hSL := algebraMap_ne_zero (A := (Model k n)[X]) (F := Model k (n + 1))
    (polyVal_ne_zero k hS)
  have hN : S * Qc + Rc = S * p := by
    apply IsFractionRing.injective (Model k n)[X] (Model k (n + 1))
    have hML := algebraMap_ne_zero (A := (Model k n)[X]) (F := Model k (n + 1))
      (polyVal_ne_zero k hM)
    have e1 : algebraMap (Model k n)[X] (Model k (n + 1)) (S * Qc + Rc) =
        listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k)) *
          algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (commonDen gs)) := by
      rw [hcombo]
      field_simp
    rw [e1, ← hdS, map_mul (algebraMap (Model k n)[X] (Model k (n + 1))) (polyVal k _) S,
      ← mul_assoc, hp, map_mul, mul_comm]
  have hRdeg : Rc.degree < S.degree := by
    refine degree_listDot_C_lt k cs _ (polyVal_ne_zero k hS) fun r hr => ?_
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    simp only [stepShape, List.mem_map] at hr'
    obtain ⟨P, -, rfl⟩ := hr'
    rw [polyVal_mod]
    exact degree_mod_lt _ (polyVal_ne_zero k hS)
  have hR0 : Rc = 0 :=
    eq_zero_of_dvd_of_degree_lt ⟨p - Qc, by linear_combination hN⟩ hRdeg
  have hQ : Qc = p := by
    rw [hR0, add_zero] at hN
    exact mul_left_cancel₀ (polyVal_ne_zero k hS) hN
  refine (shape_rows_iff k _ cs (by rw [stepShape_rems_length]; exact hcs)
    (by rw [stepShape_quots_length]; exact hcs)).mpr ⟨hR0, ?_⟩
  change Qc.natDegree ≤ _
  rw [hQ, ← natDegree_polyVal k]
  exact hpdeg

/-- The squarefree part `d` is squarefree in the model. -/
theorem squarefree_polyVal_stepShape_d [CharZero R] (gs : List (K R (nc + (n + 1)))) :
    Squarefree (polyVal k (stepShape m gs).d) := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have hE := normalPart_ne_zero m (commonDen_ne_zero gs)
  rw [squarefree_iff_mult (polyVal_ne_zero k (stepShape_parts k m gs).2.1)]
  intro t
  change mult t (polyVal k (sqfPart (normalPart m (commonDen gs)))) ≤ 1
  rw [mult_polyVal_sqfPart k hE]
  split_ifs <;> omega

/-- The squarefree part `d` is squarefree over `K R (nc + n)`. -/
theorem squarefree_stepShape_d [CharZero R] (gs : List (K R (nc + (n + 1)))) :
    Squarefree (Bridge.toPolynomial (stepShape m gs).d) := by
  have hE := normalPart_ne_zero m (commonDen_ne_zero gs)
  have h := sqfPart_spec (toPolynomial_ne_zero.mpr hE)
  change Squarefree (Bridge.toPolynomial (normalPart m (commonDen gs) /
    DensePoly.gcd (normalPart m (commonDen gs)) (normalPart m (commonDen gs)).derivative))
  rw [squarefree_iff_mult h.2.2.1]
  intro t
  rw [h.2.2.2 t]
  split_ifs <;> omega

omit [Field k] [Algebra (K R nc) k] in
/-- The squarefree part `d` is normal: prime to `θ` for `θ = exp u`. -/
theorem normalFor_stepShape_d (gs : List (K R (nc + (n + 1)))) : NormalFor m
    (stepShape m gs).d := by
  have hM := commonDen_ne_zero gs
  have hE := normalPart_spec m hM
  obtain ⟨-, hdE⟩ := sqfPart_parts (normalPart_ne_zero m hM)
  cases m with
  | prim w₀ => trivial
  | hexp w₀ =>
    change (stepShape (.hexp w₀) gs).d.coeff 0 ≠ 0
    intro h0
    apply hE.2
    have hX : (X : (K R (nc + n))[X]) ∣ Bridge.toPolynomial (normalPart (.hexp w₀)
        (commonDen gs)) :=
      (X_dvd_iff.mpr (by rw [Bridge.coeff_toPolynomial]; exact h0)).trans hdE
    rw [← Bridge.coeff_toPolynomial]
    exact X_dvd_iff.mp hX

end Shape

section Problem

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n)))

open Hex

omit [CharZero R] in
theorem val_ratDot (qs : List ℚ) (xs : List (K R (nc + n))) :
    K.val k (ratDot qs xs) = listDot (qs.map fun q : ℚ => (q : Model k n)) (xs.map (K.val k)) := by
  induction qs generalizing xs with
  | nil => simp [ratDot]
  | cons q qs ih =>
    cases xs with
    | nil => simp [ratDot]
    | cons x xs =>
      have h := ih xs
      simp only [ratDot] at h
      simp only [ratDot, List.zipWith_cons_cons, List.sum_cons, map_add, map_mul, map_ratCast,
        List.map_cons, listDot_cons, h]

omit [CharZero R] in
theorem polyVal_ratComb (qs : List ℚ) (ps : List (DensePoly (K R (nc + n)))) :
    polyVal k (ratComb qs ps) =
      listDot (qs.map fun q : ℚ => C (q : Model k n)) (ps.map (polyVal k)) := by
  induction qs generalizing ps with
  | nil => simp [ratComb, polyVal_zero]
  | cons q qs ih =>
    cases ps with
    | nil => simp [ratComb, polyVal_zero]
    | cons p ps =>
      have h := ih ps
      simp only [ratComb] at h
      simp only [ratComb, List.zipWith_cons_cons, List.foldr_cons, polyVal_add, polyVal_scale,
        map_ratCast, List.map_cons, listDot_cons, h]

/-- At a rational vector `q` that satisfies the shape rows over `ℚ`, `Σᵢ qᵢ gᵢ = (Σᵢ qᵢ Qᵢ) / d`
with `deg Σᵢ qᵢ Qᵢ ≤ deg d`. -/
theorem stepShape_at_rat [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
    (gs : List (K R (nc + (n + 1)))) (q : List ℚ) (hq : q.length = gs.length)
    (hrows : ∀ ρ ∈ qRows (stepShape m gs).rows (nc := nc), rowValue ρ q = 0) :
    listDot (q.map fun a : ℚ => (a : Model k (n + 1))) (gs.map (K.val k)) *
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (stepShape m gs).d) =
      algebraMap (Model k n)[X] (Model k (n + 1))
        (listDot (q.map fun a : ℚ => C (a : Model k n)) ((stepShape m gs).quots.map (polyVal k))) ∧
    (listDot (q.map fun a : ℚ => C (a : Model k n))
      ((stepShape m gs).quots.map (polyVal k))).natDegree ≤
        (polyVal k (stepShape m gs).d).natDegree := by
  have hC := (qRows_iff k _ q fun r hr => by rw [stepShape_rows_length m gs r hr, hq]).mp hrows
  have h := stepShape_of_rows k m gs (q.map fun a : ℚ => algebraMap (K R nc) k (a : K R nc))
    (by rw [List.length_map, hq]) hC
  have e1 : (q.map fun a : ℚ => algebraMap (K R nc) k (a : K R nc)).map
      (algebraMap k (Model k (n + 1))) = q.map fun a : ℚ => (a : Model k (n + 1)) := by
    rw [List.map_map]
    exact List.map_congr_left fun a _ =>
      map_ratCast ((algebraMap k (Model k (n + 1))).comp (algebraMap (K R nc) k)) a
  have e2 : ((q.map fun a : ℚ => algebraMap (K R nc) k (a : K R nc)).map
      fun c => C (algebraMap k (Model k n) c)) = q.map fun a : ℚ => C (a : Model k n) := by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => congrArg C
      (map_ratCast ((algebraMap k (Model k n)).comp (algebraMap (K R nc) k)) a)
  rw [e1, e2] at h
  exact h

/-- Every solution meets the shape rows over `ℚ` at `(1, λ)`. -/
theorem shapeRows_of_isLogDeriv [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
    (p : LogProblem R nc (nc + (n + 1))) {ls : List ℤ} (hls : ls.length = p.ws.length)
    (h : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (p.value k ls)) :
    ∀ ρ ∈ qRows (stepShape m (p.b :: p.ws)).rows (nc := nc),
      rowValue ρ (1 :: ls.map fun a : ℤ => (a : ℚ)) = 0 := by
  have hlen : (1 :: ls.map fun a : ℤ => (a : ℚ)).length = (p.b :: p.ws).length := by simp [hls]
  refine (qRows_iff k _ _ fun r hr => by rw [stepShape_rows_length m _ r hr, hlen]).mpr ?_
  refine stepShape_rows_of_isLogDeriv k v m _ _ (by rw [List.length_map, hlen]) ?_
  convert h using 1
  rw [LogProblem.value, List.map_cons, List.map_cons, List.map_cons, listDot_cons, List.map_map,
    List.map_map]
  congr 1
  · rw [Rat.cast_one, map_one, map_one, one_mul]
  · congr 1
    exact List.map_congr_left fun a _ => by
      simp only [Function.comp_apply]
      have := map_ratCast ((algebraMap k (Model k (n + 1))).comp (algebraMap (K R nc) k)) (a : ℚ)
      rw [RingHom.comp_apply] at this
      rw [this, Rat.cast_intCast]

omit [CharZero R] in
theorem stepShape_quots_cons (p : LogProblem R nc (nc + (n + 1))) :
    ∃ qb qs, (stepShape m (p.b :: p.ws)).quots = qb :: qs ∧ qs.length = p.ws.length := by
  refine ⟨_, _, rfl, ?_⟩
  simp

/-- After the elimination of the shape rows, `b` and every `w` of the new problem are `Q / d` with
`deg Q ≤ deg d`, for the quotients of `substQuots`. -/
theorem shapeElim_simple [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
    (p : LogProblem R nc (nc + (n + 1))) {e : Elim} (he : shapeElim m p = some e) :
    ∀ gQ ∈ ((p.subst e).b :: (p.subst e).ws).zip
        (substQuots e (stepShape m (p.b :: p.ws)).quots),
      K.val k gQ.1 * algebraMap (Model k n)[X] (Model k (n + 1))
          (polyVal k (stepShape m (p.b :: p.ws)).d) =
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k gQ.2) ∧
      (polyVal k gQ.2).natDegree ≤ (polyVal k (stepShape m (p.b :: p.ws)).d).natDegree := by
  have he' : eliminate (qRows (stepShape m (p.b :: p.ws)).rows (nc := nc)) p.ws.length
      = some e := he
  obtain ⟨hpl, hbl⟩ := eliminate_length he'
  obtain ⟨qb, qs, hq, hqs⟩ := stepShape_quots_cons m p
  have key : ∀ (c : ℚ) (N : List ℚ), N.length = p.ws.length →
      (∀ ρ ∈ qRows (stepShape m (p.b :: p.ws)).rows (nc := nc), rowValue ρ (c :: N) = 0) →
      K.val k ((c : K R (nc + (n + 1))) * p.b + ratDot N p.ws) *
          algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (stepShape m (p.b :: p.ws)).d) =
        algebraMap (Model k n)[X] (Model k (n + 1))
          (C (c : Model k n) * polyVal k qb + polyVal k (ratComb N qs)) ∧
      (C (c : Model k n) * polyVal k qb + polyVal k (ratComb N qs)).natDegree ≤
        (polyVal k (stepShape m (p.b :: p.ws)).d).natDegree := by
    intro c N hN hrows
    have h := stepShape_at_rat k m (p.b :: p.ws) (c :: N) (by simp [hN]) hrows
    rw [hq] at h
    simp only [List.map_cons, listDot_cons] at h
    rw [map_add, map_mul, map_ratCast, val_ratDot, polyVal_ratComb]
    exact h
  intro gQ hgQ
  simp only [LogProblem.subst, hq, substQuots, List.zip_cons_cons, List.mem_cons] at hgQ
  rcases hgQ with rfl | hgQ
  · have h := key 1 e.point hpl (eliminate_point he')
    simp only [Rat.cast_one, one_mul, C_1] at h
    rw [polyVal_add]
    exact h
  · rw [List.zip_map', List.mem_map] at hgQ
    obtain ⟨N, hN, rfl⟩ := hgQ
    obtain ⟨-, hhom⟩ := eliminate_basis he' hN
    have h := key 0 N (hbl N hN) hhom
    simp only [Rat.cast_zero, zero_mul, zero_add, C_0] at h
    exact h

end Problem

section Check

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

open Hex

omit [Field k] [Algebra (K R nc) k] in
theorem specialOrder_eq_zero_or (m : Monomial (K R (nc + n))) (D : DensePoly (K R (nc + n))) :
    specialOrder m D = 0 ∨ ∃ w₀, m = .hexp w₀ := by
  cases m with
  | prim w₀ => exact Or.inl rfl
  | hexp w₀ => exact Or.inr ⟨w₀, rfl⟩

/-- What the check of the logarithm arguments gives: each `ℓₖ ≠ 0`, and each
`wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` is a polynomial over a power of `θ`, a polynomial for a primitive `θ`. -/
theorem logArgsOk_spec (p : LogProblem R nc (nc + (n + 1))) (h : logArgsOk v m p = true) :
    (∀ ℓ ∈ p.logs, ℓ ≠ 0) ∧ ∀ j < p.ws.length, ∃ (P : (Model k n)[X]) (s : ℕ),
      (s = 0 ∨ ∃ w₀, m = .hexp w₀) ∧
      K.val k (p.ws.getD j 0 - logCombo (m.tower v) (p.coeffs.getD j []) p.logs) =
        algebraMap (Model k n)[X] (Model k (n + 1)) P /
          algebraMap (Model k n)[X] (Model k (n + 1)) X ^ s := by
  simp only [logArgsOk, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨hl, hw⟩ := h
  refine ⟨hl, fun j hj => ?_⟩
  set y := p.ws.getD j 0 - logCombo (m.tower v) (p.coeffs.getD j []) p.logs
  have hsize := hw j hj
  have hD := split_snd_ne_zero y
  have hE := normalPart_ne_zero m hD
  have hEc : polyVal k (normalPart m (K.split y).2) =
      C (K.val k ((normalPart m (K.split y).2).coeff 0)) := polyVal_of_size_le_one k hsize.le
  set c := K.val k ((normalPart m (K.split y).2).coeff 0)
  have hc0 : c ≠ 0 := by
    intro h0
    apply polyVal_ne_zero k hE
    rw [hEc, h0, C_0]
  have hDE := polyVal_normalPart_mul k m hD
  refine ⟨C c⁻¹ * polyVal k (K.split y).1, specialOrder m (K.split y).2,
    specialOrder_eq_zero_or m _, ?_⟩
  have hcL : algebraMap (Model k n)[X] (Model k (n + 1)) (C c) ≠ 0 :=
    algebraMap_ne_zero (C_ne_zero.mpr hc0)
  have hinv : algebraMap (Model k n)[X] (Model k (n + 1)) (C c⁻¹) =
      (algebraMap (Model k n)[X] (Model k (n + 1)) (C c))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← C_mul, inv_mul_cancel₀ hc0, C_1, map_one]
  have hXL : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  rw [val_eq_split, ← hDE, hEc, map_mul, map_mul, map_pow, hinv]
  field_simp

/-- At an irreducible `P`, `P Σₖ cₖ ℓₖ′/ℓₖ` is integral: each `ℓₖ′/ℓₖ` is `e P′/P` up to an
integral term. -/
theorem integralAt_mul_val_logCombo {P : (Model k n)[X]} (hP : Irreducible P)
    (cs : List (K R nc)) (ls : List (K R (nc + (n + 1)))) :
    IntegralAt P (algebraMap (Model k n)[X] (Model k (n + 1)) P *
      K.val k (n := n + 1) (logCombo (m.tower v) cs ls)) := by
  have hD := modelDer_tower_algebraMap k v m
  have hPL : algebraMap (Model k n)[X] (Model k (n + 1)) P ≠ 0 := algebraMap_ne_zero hP.ne_zero
  induction cs generalizing ls with
  | nil =>
    simp only [logCombo, List.zipWith_nil_left, List.sum_nil, map_zero, mul_zero]
    exact IntegralAt.zero hP.prime
  | cons c cs ih =>
    cases ls with
    | nil =>
      simp only [logCombo, List.zipWith_nil_right, List.sum_nil, map_zero, mul_zero]
      exact IntegralAt.zero hP.prime
    | cons ℓ ls =>
      have h := ih ls
      simp only [logCombo] at h
      simp only [logCombo, List.zipWith_cons_cons, List.sum_cons, map_add, mul_add]
      refine IntegralAt.add hP.prime ?_ h
      obtain ⟨e, he⟩ := exists_logDer_sub hD hP (K.val k ℓ)
      have hB : IntegralAt P (algebraMap (Model k n)[X] (Model k (n + 1)) P *
          (modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k ℓ) / K.val k ℓ)) := by
        have hPP : algebraMap (Model k n)[X] (Model k (n + 1)) P *
            (modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
              (algebraMap (Model k n)[X] (Model k (n + 1)) P) /
                algebraMap (Model k n)[X] (Model k (n + 1)) P) =
            modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
              (algebraMap (Model k n)[X] (Model k (n + 1)) P) := mul_div_cancel₀ _ hPL
        have e1 : algebraMap (Model k n)[X] (Model k (n + 1)) P *
            (modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k ℓ) / K.val k ℓ) =
            algebraMap (Model k n)[X] (Model k (n + 1)) P *
              (modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k ℓ) / K.val k ℓ -
                e * (modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
                  (algebraMap (Model k n)[X] (Model k (n + 1)) P) /
                    algebraMap (Model k n)[X] (Model k (n + 1)) P)) +
              e * modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
                (algebraMap (Model k n)[X] (Model k (n + 1)) P) := by
          linear_combination (e : Model k (n + 1)) * hPP
        rw [e1]
        refine ((integralAt_algebraMap hP.prime P).mul hP.prime he).add hP.prime ?_
        rw [hD]
        exact (integralAt_intCast hP.prime e).mul hP.prime (integralAt_algebraMap hP.prime _)
      have hA : IntegralAt P (K.val k (K.ofBase (nc + (n + 1)) c)) := by
        rw [K.val_ofBase, algebraMap_const k]
        exact integralAt_algebraMap hP.prime _
      rw [map_mul, map_div₀, K.val_der,
        show ∀ a b : Model k (n + 1), algebraMap (Model k n)[X] (Model k (n + 1)) P * (a * b) =
          a * (algebraMap (Model k n)[X] (Model k (n + 1)) P * b) from fun a b => by ring]
      exact hA.mul hP.prime hB

/-- In an admissible tower, an irreducible factor of a normal polynomial is normal. -/
theorem not_dvd_delta_of_dvd [CharZero R]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {E : DensePoly (K R (nc + n))} (hE : NormalFor m E) {P : (Model k n)[X]} (hP : Irreducible P)
    (hPE : P ∣ polyVal k E) :
    ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) P := by
  have hc := noNewConstants_of_admissible v m k hk
  have hdeg : 0 < P.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP)
  cases m with
  | prim w₀ =>
    have e : polyVal k (Monomial.prim w₀).deriv = C (K.val k w₀) := polyVal_C k w₀
    change NoNewConstants (Model k n) (stepDer _ (algebraMap _ _ (polyVal k _))) at hc
    rw [e] at hc ⊢
    exact prim_normal hc hdeg
  | hexp w₀ =>
    have e : polyVal k (Monomial.hexp w₀).deriv = C (K.val k w₀) * X := by
      change polyVal k (DensePoly.monomial 1 w₀) = _
      rw [polyVal_monomial, C_mul_X_eq_monomial]
    change NoNewConstants (Model k n) (stepDer _ (algebraMap _ _ (polyVal k _))) at hc
    rw [e] at hc ⊢
    refine hexp_normal hc hdeg fun h0 => ?_
    have hE0 : (polyVal k E).coeff 0 ≠ 0 := by
      rw [coeff_polyVal]
      exact (map_ne_zero_iff _ (K.val_injective k)).mpr hE
    exact hE0 (X_dvd_iff.mp ((X_dvd_iff.mpr h0).trans hPE))

/-- In an admissible tower the check of the logarithm arguments passes on a well-formed problem
whose `wⱼ` have at most simple normal poles: `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ = D u` has at most simple normal
poles, so `u` has none, and neither has `D u`. -/
theorem logArgsOk_of_wellFormed [CharZero R]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (p : LogProblem R nc (nc + (n + 1))) (hp : p.WellFormed (m.tower v))
    (hs : ∀ w ∈ p.ws, ∀ P : (Model k n)[X], Irreducible P →
      ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) P →
        IntegralAt P (algebraMap (Model k n)[X] (Model k (n + 1)) P * K.val k w)) :
    logArgsOk v m p = true := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have hD := modelDer_tower_algebraMap k v m
  simp only [logArgsOk, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, List.mem_range,
    beq_iff_eq]
  refine ⟨hp.logs_ne_zero, fun j hj => ?_⟩
  obtain ⟨u, hu⟩ := hp.derivative j hj
  set y := p.ws.getD j 0 - logCombo (m.tower v) (p.coeffs.getD j []) p.logs with hy
  have hyu : y = K.der (m.tower v) u := by
    rw [hy, ← hu]
    ring
  have hint : ∀ P : (Model k n)[X], Irreducible P →
      ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) P →
        IntegralAt P (K.val k y) := by
    intro P hP hn
    have hmem : p.ws.getD j 0 ∈ p.ws := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    have hw := hs _ hmem P hP hn
    have hl := integralAt_mul_val_logCombo k v m hP (p.coeffs.getD j []) p.logs
    have hPu : IntegralAt P (algebraMap (Model k n)[X] (Model k (n + 1)) P *
        modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k u)) := by
      rw [← K.val_der, ← hyu, hy, map_sub, mul_sub]
      exact hw.sub hP.prime hl
    rw [hyu, K.val_der]
    exact (integralAt_of_mul_der hD hP hn hPu).der hD hP.prime
  have hD0 := split_snd_ne_zero y
  have hE := normalPart_ne_zero m hD0
  by_contra hsize
  have hpos : 0 < (polyVal k (normalPart m (K.split y).2)).natDegree := by
    rw [natDegree_polyVal]
    have h0 : (normalPart m (K.split y).2).size ≠ 0 := fun h0 =>
      hE ((DensePoly.size_eq_zero_iff _).mp h0)
    omega
  obtain ⟨P, hP, hPE⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos _ hpos) (polyVal_ne_zero k hE)
  have hPD : P ∣ polyVal k (K.split y).2 :=
    hPE.trans ⟨_, (polyVal_normalPart_mul k m hD0).symm⟩
  have hn := not_dvd_delta_of_dvd k v m hk (normalPart_spec m hD0).2 hP hPE
  have hPN : ¬ P ∣ polyVal k (K.split y).1 := fun hPN =>
    hP.not_isUnit ((isCoprime_polyVal_split k y).isUnit_of_dvd' hPN hPD)
  exact not_integralAt hP.prime hPN hPD (polyVal_ne_zero k hD0)
    (by rw [← val_eq_split]; exact hint P hP hn)

end Check

section LogDeriv

variable {F : Type} [Field F] {D : Derivation ℤ F F}

theorem IsLogDeriv.add {x y : F} (hx : IsLogDeriv D x) (hy : IsLogDeriv D y) :
    IsLogDeriv D (x + y) := by
  obtain ⟨z₁, hz₁, h₁⟩ := hx
  obtain ⟨z₂, hz₂, h₂⟩ := hy
  refine ⟨z₁ * z₂, mul_ne_zero hz₁ hz₂, ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h₁, h₂]
  ring

theorem IsLogDeriv.neg {x : F} (hx : IsLogDeriv D x) : IsLogDeriv D (-x) := by
  obtain ⟨z, hz, h⟩ := hx
  refine ⟨1 / z, one_div_ne_zero hz, ?_⟩
  rw [der_div, Derivation.map_one_eq_zero, h]
  field_simp
  ring

theorem IsLogDeriv.sub {x y : F} (hx : IsLogDeriv D x) (hy : IsLogDeriv D y) :
    IsLogDeriv D (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem IsLogDeriv.natCast_mul {x : F} (hx : IsLogDeriv D x) (j : ℕ) :
    IsLogDeriv D ((j : F) * x) := by
  induction j with
  | zero => simpa using isLogDeriv_zero D
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact ih.add hx

end LogDeriv

section Transfer

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ} [CharZero R] {n : ℕ} {k : Type} [Field k] [Algebra (K R nc) k]
  {D : Derivation ℤ (Model k n) (Model k n)}

/-- An integer solution that meets the rows of an elimination is `back μ` for an integral `μ`,
and `μ` gives the same element. -/
theorem elim_solution {p : LogProblem R nc (nc + n)} {rows : List (List ℚ)} {e : Elim}
    (he : eliminate rows p.ws.length = some e) {ls : List ℤ} (hls : ls.length = p.ws.length)
    (hrows : ∀ r ∈ rows, rowValue r (1 :: ls.map fun a : ℤ => (a : ℚ)) = 0) :
    ∃ μ : List ℤ, μ.length = e.basis.length ∧ e.back μ = some ls ∧
      (p.subst e).b + intDot μ (p.subst e).ws = p.b + intDot ls p.ws := by
  obtain ⟨μq, hμl, hcombo, hmem⟩ := eliminate_complete he (by simpa using hls) hrows
  have hμ : (μq.map (·.num)).map (fun a : ℤ => (a : ℚ)) = μq := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id μq]
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp (hmem a ha)
    simp
  have hb : e.back (μq.map (·.num)) = some ls := back_of_eq (by rw [hμ, hcombo])
  exact ⟨μq.map (·.num), by simpa using hμl, hb, subst_back he hb⟩

/-- Elimination by rows keeps a unique solution unique. When `μ'` also solves the substituted
problem, `λ₁ = λ₀ + Σₗ μ'ₗ Nₗ` makes `b + Σⱼ λ₁ⱼ wⱼ` a logarithmic derivative, and so does
`λ + D (λ₁ − λ)` for the integer `D` that clears the denominators of `λ₁ − λ`. -/
theorem elim_unique {p : LogProblem R nc (nc + n)} {rows : List (List ℚ)} {e : Elim}
    (he : eliminate rows p.ws.length = some e) {ls : List ℤ} (hls : ls.length = p.ws.length)
    (hsol : IsLogDeriv D (K.val k (p.b + intDot ls p.ws)))
    (huniq : ∀ ms : List ℤ, ms.length = p.ws.length →
      IsLogDeriv D (K.val k (p.b + intDot ms p.ws)) → ms = ls)
    {μ : List ℤ} (hμ : μ.length = e.basis.length) (hb : e.back μ = some ls)
    {μ' : List ℤ} (hμ' : μ'.length = e.basis.length)
    (h' : IsLogDeriv D (K.val k ((p.subst e).b + intDot μ' (p.subst e).ws))) : μ' = μ := by
  set m := p.ws.length with hm
  set l₁ := e.combo (μ'.map fun a : ℤ => (a : ℚ)) with hl₁
  have hl₁len : l₁.length = m := by rw [hl₁, combo_length]; exact (eliminate_length he).1
  rw [← ratDot_intCast, subst_value (eliminate_length he).1] at h'
  set δ := (List.range m).map fun j => l₁.getD j 0 - ((ls.getD j 0 : ℤ) : ℚ) with hδ
  obtain ⟨Dn, z, hDn, -, hz⟩ := exists_intVector δ
  have hzj : ∀ j < m, ((z.getD j 0 : ℤ) : ℚ) = (l₁.getD j 0 - (ls.getD j 0 : ℚ)) * Dn := by
    intro j hj
    have h1 := congrArg (fun L : List ℚ => L.getD j 0) hz
    rw [getD_map_of_zero _ 0 _ (by simp), getD_map_of_zero _ 0 (· * (Dn : ℚ)) (by simp)] at h1
    rw [h1, hδ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
  set l₂ := (List.range m).map fun j => ls.getD j 0 + z.getD j 0 with hl₂
  have hsum : p.b + intDot l₂ p.ws = (p.b + intDot ls p.ws) +
      (Dn : K R (nc + n)) * ((p.b + ratDot l₁ p.ws) - (p.b + intDot ls p.ws)) := by
    rw [← ratDot_intCast l₂, ← ratDot_intCast ls, ratDot_eq_sum, ratDot_eq_sum, ratDot_eq_sum]
    have e1 : ∀ j ∈ Finset.range m,
        ((((l₂.map fun a : ℤ => (a : ℚ)).getD j 0 : ℚ) : K R (nc + n)) * p.ws.getD j 0) =
          (((ls.map fun a : ℤ => (a : ℚ)).getD j 0 : ℚ) : K R (nc + n)) * p.ws.getD j 0 +
            (Dn : K R (nc + n)) * ((l₁.getD j 0 : K R (nc + n)) * p.ws.getD j 0 -
              (((ls.map fun a : ℤ => (a : ℚ)).getD j 0 : ℚ) : K R (nc + n)) * p.ws.getD j 0) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hl₂j : (l₂.map fun a : ℤ => (a : ℚ)).getD j 0 =
          ((ls.getD j 0 + z.getD j 0 : ℤ) : ℚ) := by
        rw [getD_map_of_zero _ 0 _ (by simp)]
        congr 1
        rw [hl₂, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj',
          Option.map_some, Option.getD_some]
      have hlsj : (ls.map fun a : ℤ => (a : ℚ)).getD j 0 = ((ls.getD j 0 : ℤ) : ℚ) :=
        getD_map_of_zero _ 0 _ (by simp) j
      rw [hl₂j, hlsj]
      have h2 : (((z.getD j 0 : ℤ) : ℚ) : K R (nc + n)) =
          (((l₁.getD j 0 - (ls.getD j 0 : ℚ)) * Dn : ℚ) : K R (nc + n)) := by rw [hzj j hj']
      push_cast at h2 ⊢
      rw [h2]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  have h₂ : IsLogDeriv D (K.val k (p.b + intDot l₂ p.ws)) := by
    rw [hsum, map_add, map_mul, map_natCast, map_sub]
    exact hsol.add ((h'.sub hsol).natCast_mul Dn)
  have hl₂ls : l₂ = ls := huniq l₂ (by simp [hl₂]) h₂
  have hl₁ls : l₁ = ls.map fun a : ℤ => (a : ℚ) := by
    refine List.ext_getElem (by simp [hl₁len, hls]) fun j h1 h2 => ?_
    have hj : j < m := by rwa [hl₁len] at h1
    have hz0 : z.getD j 0 = 0 := by
      have h3 := congrArg (fun L : List ℤ => L.getD j 0) hl₂ls
      simp only [hl₂, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some] at h3
      rw [List.getD_eq_getElem?_getD]
      omega
    have h4 := hzj j hj
    rw [hz0, Int.cast_zero, eq_comm, mul_eq_zero, sub_eq_zero] at h4
    have hD : (Dn : ℚ) ≠ 0 := by exact_mod_cast hDn
    have h5 := h4.resolve_right hD
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at h5
    rw [h5, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  have hcast := eliminate_combo_injective he (by simpa using hμ') (by simpa using hμ)
    (hl₁ls.trans (back_some hb))
  exact List.map_injective_iff.mpr Int.cast_injective hcast

/-- Elimination by rows that every solution meets: when the substituted problem has the unique
solution `μ`, its back substitution is the unique solution of the problem. -/
theorem elim_unique_down {p : LogProblem R nc (nc + n)} {rows : List (List ℚ)} {e : Elim}
    (he : eliminate rows p.ws.length = some e)
    (hnec : ∀ ms : List ℤ, ms.length = p.ws.length → IsLogDeriv D (K.val k (p.b + intDot ms p.ws)) →
      ∀ r ∈ rows, rowValue r (1 :: ms.map fun a : ℤ => (a : ℚ)) = 0)
    {μ ls : List ℤ} (hb : e.back μ = some ls)
    (huniq : ∀ μ' : List ℤ, μ'.length = e.basis.length →
      IsLogDeriv D (K.val k ((p.subst e).b + intDot μ' (p.subst e).ws)) → μ' = μ) :
    ∀ ms : List ℤ, ms.length = p.ws.length →
      IsLogDeriv D (K.val k (p.b + intDot ms p.ws)) → ms = ls := by
  intro ms hms h
  obtain ⟨μ', hμ', hb', hval⟩ := elim_solution he hms (hnec ms hms h)
  have := huniq μ' hμ' (by rw [hval]; exact h)
  rw [this, hb] at hb'
  exact (Option.some.inj hb').symm

end Transfer

end SympyProofs.Calculus.RischExpLog
