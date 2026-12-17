module

public import SympyProofs.Calculus.RischExpLog.Field.Alpha

/-! The constants have no algebraic constant: `pα = 0`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

/-- No algebraic constant: `pα = 0`. -/
scoped instance : Alpha (0 : Hex.DensePoly ℤ) := Alpha.none

end SympyProofs.Calculus.RischExpLogDecide
