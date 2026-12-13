module

public import SympyProofs.Calculus.RischExpLogFrontend.Driver.Program

/-! The benchmark executable: one integrand in SymPy's syntax per run. It prints the phases
`building`, `integrating` and `checking` as they start, so that the runner can time each one, and
then one status: `verified`, `nonelementary`, `wrong derivative`, `rejected` or `out of scope`.
Run with `lake build rischexplog-integral && .lake/build/bin/rischexplog-integral 'EXPR'`. -/

public section

namespace SympyProofs.Calculus.RischExpLogFrontend.Bench

/-- Print a line at once, so that the runner sees each phase as it starts. -/
def status (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

end SympyProofs.Calculus.RischExpLogFrontend.Bench

/-- Integrate one expression in `x`; the suite runner gives each one a fresh process. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [src] =>
    SympyProofs.Calculus.RischExpLogFrontend.integralCase src
      SympyProofs.Calculus.RischExpLogFrontend.Bench.status
    return 0
  | _ =>
    IO.eprintln "usage: rischexplog-integral 'expression in x'"
    return 2
