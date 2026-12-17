module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Report

/-! The benchmark executable: one integrand in SymPy's syntax and its point `q` per run. It
prints the phases `building`, `integrating` and `checking` as they start, so that the runner can
time each one, information lines, and then one status: `elementary`, `nonelementary`,
`wrong derivative`, `not regular` or `refused`. Run with
`lake build rischexplog-decide && .lake/build/bin/rischexplog-decide 'EXPR' --at -1`. -/

public section

namespace SympyProofs.Calculus.RischExpLogDecide.Bench

/-- Print a line at once, so that the runner sees each phase as it starts. -/
def status (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

/-- A rational number `p` or `p/q`. -/
def parseRat (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [p] => p.toInt?.map fun p => (p : ℚ)
  | [p, q] => do
    let p ← p.toInt?
    let q ← q.toNat?
    if q = 0 then none else some ((p : ℚ) / q)
  | _ => none

end SympyProofs.Calculus.RischExpLogDecide.Bench

open SympyProofs.Calculus.RischExpLogDecide in
/-- Decide one expression in `x`; the suite runner gives each one a fresh process. -/
def main (args : List String) : IO UInt32 := do
  let usage := "usage: rischexplog-decide 'expression in x' --at q"
  match args with
  | [src, "--at", q] =>
    match Bench.parseRat q with
    | some t =>
      decideCase src t Bench.status
      return 0
    | none =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2
