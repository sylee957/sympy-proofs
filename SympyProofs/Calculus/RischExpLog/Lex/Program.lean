module

public import HexMvPoly

/-! The lexicographic order on exponent vectors, read in place. Hex's `Mono.lex` compares the
lists of the two vectors, which compiled code builds at every comparison; `lexArray` reads the
entries of the arrays, one index at a time from variable `0`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

/-- The lexicographic comparison of `a` and `b` on the `k` indices from `i`. -/
def lexFrom {n : Nat} (a b : Mono n) : Nat → Nat → Ordering
  | 0, _ => .eq
  | k + 1, i =>
    match compare (a.toArray.getD i 0) (b.toArray.getD i 0) with
    | .eq => lexFrom a b k (i + 1)
    | o => o

/-- The lexicographic order on exponent vectors, variable `0` most significant. -/
def lexArray {n : Nat} (a b : Mono n) : Ordering := lexFrom a b n 0

end SympyProofs.Calculus.RischExpLog
