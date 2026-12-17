module

public import SympyProofs.Calculus.RischExpLog.Modular.Program
public import SympyProofs.Calculus.RischExpLog.Bridge.Extra
public import SympyProofs.Calculus.RischExpLog.Bridge.Resultant
public import HexModArith
public import HexModArithTheory.Ring

/-! Hex's `ZMod64 q` is a field for `q = modPrime` and the seven primes below it, each prime by
Hex's trial division, which the kernel checks. With an algebraic constant, the coprimality test
of `Step/` sends `α` to a root of its minimal polynomial modulo one of them, from `rootMod`, which
checks it. A resultant is not `0`
when its image under a ring map to `ZMod64 q` that keeps the degrees is not `0`, since the
resultant of the images is the image of the resultant. -/

@[expose] public section

open HexPolyTheory (natDegree_toPolynomial toPolynomial)

namespace SympyProofs.Calculus.RischExpLog

open Hex
open scoped HexModArithTheory.ZMod64

/-- `modPrime` is below `2³¹`, as `ZMod64` takes it. -/
instance : ZMod64.Bounds modPrime := ⟨by decide, by decide⟩

/-- `modPrime` is prime. -/
theorem modPrime_prime : Hex.Nat.Prime modPrime := Hex.Nat.isPrimeTrial_isPrime (by decide)

/-- `ZMod64 modPrime` is a field. -/
instance : ZMod64.PrimeModulus modPrime := ZMod64.primeModulusOfPrime modPrime_prime

/-- `2147483629` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483629 := ⟨by decide, by decide⟩
/-- `2147483629` is prime. -/
instance : ZMod64.PrimeModulus 2147483629 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483587` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483587 := ⟨by decide, by decide⟩
/-- `2147483587` is prime. -/
instance : ZMod64.PrimeModulus 2147483587 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483579` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483579 := ⟨by decide, by decide⟩
/-- `2147483579` is prime. -/
instance : ZMod64.PrimeModulus 2147483579 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483563` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483563 := ⟨by decide, by decide⟩
/-- `2147483563` is prime. -/
instance : ZMod64.PrimeModulus 2147483563 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483549` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483549 := ⟨by decide, by decide⟩
/-- `2147483549` is prime. -/
instance : ZMod64.PrimeModulus 2147483549 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483543` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483543 := ⟨by decide, by decide⟩
/-- `2147483543` is prime. -/
instance : ZMod64.PrimeModulus 2147483543 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483497` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483497 := ⟨by decide, by decide⟩
/-- `2147483497` is prime. -/
instance : ZMod64.PrimeModulus 2147483497 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))

variable {q : ℕ} [ZMod64.Bounds q]

/-- Division in `ZMod64 q` is exact for a prime `q`. -/
instance [ZMod64.PrimeModulus q] : ExactDivLaws (ZMod64 q) where
  mul_div_cancel_right a b hb := by
    change a * b * b⁻¹ = a
    rw [mul_assoc, show b * b⁻¹ = 1 from ZMod64.mul_inv_eq_one_of_ne_zero hb]
    exact Lean.Grind.Semiring.mul_one a

/-- `rootMod` gives a root of `pα` modulo `q`. -/
theorem rootMod_spec {pα : DensePoly ℤ} {r : ℤ} (h : rootMod q pα = some r) :
    Polynomial.eval₂ (Int.castRingHom (ZMod64 q)) (r : ZMod64 q) (toPolynomial pα) = 0 := by
  unfold rootMod at h
  dsimp only at h
  split at h
  · split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst h
      rw [beq_iff_eq] at he
      rw [← Polynomial.eval_map, ← Bridge.toPolynomial_ofCoeffs_map,
        HexPolyTheory.eval_toPolynomial]
      exact he
    · simp at h
  · simp at h

/-- A resultant over `T` is not `0` when its image under a ring map `φ` to `ZMod64 q`, for a prime
`q`, is not, and `φ` keeps the degrees: for polynomials over `S` read in `T` by `ψ`. -/
theorem resultant_ne_zero_of_map [ZMod64.PrimeModulus q] {S T : Type} [CommRing S]
    [DecidableEq S] [CommRing T] (ψ : S →+* T) (φ : T →+* ZMod64 q) {P Q : DensePoly S}
    (hP : (DensePoly.ofCoeffs (P.toArray.map (φ.comp ψ))).size = P.size)
    (hQ : (DensePoly.ofCoeffs (Q.toArray.map (φ.comp ψ))).size = Q.size)
    (h : DensePoly.resultant (DensePoly.ofCoeffs (P.toArray.map (φ.comp ψ)))
      (DensePoly.ofCoeffs (Q.toArray.map (φ.comp ψ))) ≠ 0) :
    ((toPolynomial P).map ψ).resultant ((toPolynomial Q).map ψ)
      ((toPolynomial P).map ψ).natDegree ((toPolynomial Q).map ψ).natDegree ≠ 0 := by
  intro h0
  apply h
  have deg : ∀ {R : DensePoly S},
      (DensePoly.ofCoeffs (R.toArray.map (φ.comp ψ))).size = R.size →
        (DensePoly.ofCoeffs (R.toArray.map (φ.comp ψ))).natDegree =
          ((toPolynomial R).map ψ).natDegree := by
    intro R hR
    have e : (DensePoly.ofCoeffs (R.toArray.map (φ.comp ψ))).natDegree =
        (toPolynomial R).natDegree := by
      rw [DensePoly.natDegree_eq_size_sub_one, hR, natDegree_toPolynomial,
        DensePoly.natDegree_eq_size_sub_one]
    have e' : (DensePoly.ofCoeffs (R.toArray.map (φ.comp ψ))).natDegree =
        (((toPolynomial R).map ψ).map φ).natDegree := by
      rw [← natDegree_toPolynomial, Bridge.toPolynomial_ofCoeffs_map, Polynomial.map_map]
    refine le_antisymm ?_ ?_
    · rw [e']
      exact Polynomial.natDegree_map_le
    · rw [e]
      exact Polynomial.natDegree_map_le
  rw [Hex.DensePoly.toPolynomial_resultant, deg hP, deg hQ, Bridge.toPolynomial_ofCoeffs_map,
    Bridge.toPolynomial_ofCoeffs_map, ← Polynomial.map_map, ← Polynomial.map_map,
    Polynomial.resultant_map_map, h0, map_zero]
  rfl

/-- A resultant over `S` is not `0` when its image under a ring map `φ` to `ZMod64 q`, for a prime
`q`, is not, and `φ` keeps the degrees. -/
theorem resultant_ne_zero_of_mod [ZMod64.PrimeModulus q] {S : Type} [CommRing S] [DecidableEq S]
    (φ : S →+* ZMod64 q) {P Q : DensePoly S}
    (hP : (DensePoly.ofCoeffs (P.toArray.map φ)).size = P.size)
    (hQ : (DensePoly.ofCoeffs (Q.toArray.map φ)).size = Q.size)
    (h : DensePoly.resultant (DensePoly.ofCoeffs (P.toArray.map φ))
      (DensePoly.ofCoeffs (Q.toArray.map φ)) ≠ 0) :
    (toPolynomial P).resultant (toPolynomial Q) (toPolynomial P).natDegree
      (toPolynomial Q).natDegree ≠ 0 := by
  have := resultant_ne_zero_of_map (RingHom.id S) φ hP hQ h
  rwa [Polynomial.map_id, Polynomial.map_id] at this

end SympyProofs.Calculus.RischExpLog
