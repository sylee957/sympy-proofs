import SympyProofs.RouthHurwitz.Table.Basic

/-! Executable row operations on fixed-width vectors: initial rows, repairs, the numeric result
and its acceptance test. The loops that use them are in `Exact.Basic` and `Parametric.Basic`. -/
namespace RouthHurwitz.Table

variable {K : Type*}

section Rows
variable [Ring K] [DecidableEq K]

/-- Linear scan restricted to indices known to lie inside the row. -/
def scan {W : ℕ} (w : Fin (W + 1)) (raw : Vector K W) : ℕ :=
  (List.finRange w.val).findIdx (fun j => decide (raw[j.val]'(by omega) ≠ 0))

/-- Nonempty rows and the active-prefix bound are encoded in the parameter types. -/
def repair {W : ℕ} (d : ℕ) (w : Fin (W + 2))
    (previous raw : Vector K (W + 1)) : Vector K (W + 1) × Bool := Id.run do
  let k := scan w raw
  if k < w then
    if raw[0] = 0 then
      let row := Vector.ofFn (fun j : Fin (W + 1) =>
        if h : j.val + k < w then raw[j.val] + (-1 : K) ^ k * raw[j.val + k]'(by omega)
        else raw[j.val])
      return (row, true)
    else
      return (raw, true)
  else
    return (Vector.ofFn (fun j : Fin (W + 1) => previous[j.val] * (d - 2 * j.val : ℕ)), false)

/-- Finite table with fixed-width rows and the accumulated count and degeneracy flag. -/
structure Result (K : Type*) (W : ℕ) where
  rows : List (Vector K W)
  signChanges : ℕ
  /-- A zero raw row occurred, or the input polynomial was zero. -/
  degenerate : Bool
  deriving Repr, DecidableEq

/-- Form a row from descending coefficients, padding beyond the degree with zero. -/
def initialCoefficients (n : ℕ) (coeff : ℕ → K) (parity : ℕ) : Vector K (width n) :=
  Vector.ofFn (fun j => if 2*j.val+parity ≤ n then coeff (n-(2*j.val+parity)) else 0)

end Rows

namespace Bounds

theorem width_pos (n : ℕ) : 0 < width n := by simp [width]
theorem activeWidth_le (n i : ℕ) : activeWidth n i ≤ width n := Nat.sub_le _ _
theorem next_index_lt (n k j : ℕ) (h : j < activeWidth n (k + 2)) :
    j + 1 < width n := by
  dsimp [activeWidth] at h
  have : 0 < (k + 2) / 2 := by omega
  omega

/-- Identify the current index from the processed prefix of a range loop. -/
theorem range_split {n k : ℕ} {pref suff : List ℕ}
    (h : List.range n = pref ++ k :: suff) : k = pref.length ∧ k < n := by
  have hlen := congrArg List.length h
  simp only [List.length_range, List.length_append, List.length_cons] at hlen
  have hi : pref.length < n := by omega
  have he := congrArg (fun xs => xs[pref.length]?) h
  have hk : k = pref.length := by
    simpa [List.getElem?_range hi, List.getElem?_append_right] using he.symm
  exact ⟨hk, hk ▸ hi⟩

end Bounds

/-- Constant-time acceptance check using the accumulated state. -/
def accepts {W : ℕ} (result : Result K W) : Bool :=
  !result.degenerate && decide (result.signChanges = 0)

end RouthHurwitz.Table
