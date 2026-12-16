import SympyProofs.RouthHurwitz.Algorithms.Exact.Basic

/-! The loop of `Exact.run` as a fold, for the proofs. -/
namespace RouthHurwitz.Exact.Proofs
open Hex
variable {A : Type*} [CommRing A] [LinearOrder A] [Div A]

/-- The variables of the loop: `upper`, `raw`, `rows`, `signChanges`, `degenerate`, `divisor`,
and `nextDivisor`. -/
abbrev Locals (A : Type*) [CommRing A] [LinearOrder A] :=
  DensePoly A × DensePoly A × List (DensePoly A) × ℕ × Bool × A × A

def start (p : DensePoly A) : Locals A :=
  let upper := row p.natDegree fun j => p.coeff (p.natDegree - 2*j)
  (upper, row (p.natDegree - 1) fun j => p.coeff (p.natDegree - 1 - 2*j),
    [upper], 0, decide (p = 0), 1, 1)

/-- The divisor used by the elimination of one pass. -/
def passDivisor (s : Locals A) : A := if s.2.1.coeff 0 = 0 then 1 else s.2.2.2.2.2.1

def step (d : ℕ) (s : Locals A) : Locals A :=
  let lower := repair d s.1 s.2.1
  (lower, eliminate d s.1 lower (passDivisor s), s.2.2.1 ++ [lower],
    s.2.2.2.1 + if s.1.coeff 0 * lower.coeff 0 < 0 then 1 else 0,
    s.2.2.2.2.1 || decide (s.2.1 = 0),
    if s.2.1.coeff 0 = 0 then 1 else s.2.2.2.2.2.2, |lower.coeff 0|)

/-- The state after `k` passes. -/
def loop (p : DensePoly A) (k : ℕ) : Locals A :=
  (List.range k).foldl (fun s k => step (p.natDegree - k) s) (start p)

theorem loop_succ (p : DensePoly A) (k : ℕ) :
    loop p (k+1) = step (p.natDegree - k) (loop p k) := by
  simp [loop, List.range_succ]

theorem run_eq (p : DensePoly A) :
    run p = { rows := (loop p p.natDegree).2.2.1, signChanges := (loop p p.natDegree).2.2.2.1,
              degenerate := (loop p p.natDegree).2.2.2.2.1 } := by
  simp only [run, List.forIn_pure_yield_eq_foldl]
  rfl

end RouthHurwitz.Exact.Proofs
