module

public import SympyProofs.Calculus.RischExpLog
public import Mathlib.Algebra.GCDMonoid.Nat

/-! Compiled timings of `+`, `×`, `⁻¹` and `D` in `K ℤ n` for `n ≤ 3`. The tower is
`x, eˣ, log x`; variable `0` is the newest generator. Run with
`lake build rischexplog-timing && .lake/build/bin/rischexplog-timing`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog.Test

open SympyProofs.Calculus.RischExpLog

/-- Time `k` evaluations of `f`, in microseconds per evaluation. -/
def timeIt {α : Type} (k : ℕ) (f : Unit → α) (use : α → Bool) : IO Float := do
  let t0 ← IO.monoNanosNow
  let mut ok := true
  for _ in [0:k] do
    ok := ok && use (f ())
  let t1 ← IO.monoNanosNow
  if !ok then IO.println "  (unexpected zero)"
  return (t1 - t0).toFloat / 1000.0 / k.toFloat

/-- One row of measurements at one height. -/
def row {n : ℕ} (label : String) (v : Fin (n + 1) → K ℤ (n + 1)) (f g : K ℤ (n + 1)) (k : ℕ) :
    IO Unit := do
  IO.println s!"{label}: start"
  (← IO.getStdout).flush
  let nz : K ℤ (n + 1) → Bool := fun z => z != 0
  let add ← timeIt k (fun _ => f + g) nz
  let mul ← timeIt k (fun _ => f * g) nz
  let inv ← timeIt k (fun _ => g⁻¹) nz
  let der ← timeIt k (fun _ => K.der v f) (fun _ => true)
  let der2 ← timeIt k (fun _ => K.der v (K.der v g)) (fun _ => true)
  let split ← timeIt k (fun _ => K.split g) (fun s => s.2.size > 0)
  IO.println s!"{label}: + {add.toString} µs, × {mul.toString} µs, ⁻¹ {inv.toString} µs, \
    D {der.toString} µs, D² {der2.toString} µs, split {split.toString} µs"
  (← IO.getStdout).flush

def main : IO Unit := do
  -- height 1: x
  let x1 : K ℤ 1 := K.gen 0
  let v1 : Fin 1 → K ℤ 1 := fun _ => 1
  row "height 1" v1 ((x1 + 1) / (x1 ^ 2 + 2)) ((x1 + 3) ^ 4 / (2 * x1 - 1) ^ 3) 200
  -- height 2: x, t = eˣ (variable 0 is t)
  let t2 : K ℤ 2 := K.gen 0
  let x2 : K ℤ 2 := K.gen 1
  let v2 : Fin 2 → K ℤ 2 := ![t2, 1]
  row "height 2" v2 ((x2 * t2 + 1) / (x2 ^ 2 + t2 + 1)) ((x2 + t2) ^ 4 / (x2 * t2 - 1) ^ 3) 50
  -- height 3: x, t₁ = eˣ, t₂ = log x (variable 0 is t₂)
  let l3 : K ℤ 3 := K.gen 0
  let t3 : K ℤ 3 := K.gen 1
  let x3 : K ℤ 3 := K.gen 2
  let v3 : Fin 3 → K ℤ 3 := ![1 / x3, t3, 1]
  row "height 3" v3 ((x3 * t3 + l3 ^ 2) / (x3 ^ 2 + t3 * l3 + 1))
    ((x3 + t3 + l3) ^ 4 / (x3 * t3 - l3) ^ 3) 10

end SympyProofs.Calculus.RischExpLog.Test

def main : IO Unit := SympyProofs.Calculus.RischExpLog.Test.main
