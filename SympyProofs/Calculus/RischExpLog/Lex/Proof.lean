module

public import SympyProofs.Calculus.RischExpLog.Lex.Program

/-! `lexArray` is Hex's `Mono.lex`, and so a monomial order. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

/-- `lexFrom` on the `k` indices from `i` compares the lists of the entries from `i`. -/
theorem lexFrom_eq {n : Nat} (a b : Mono n) (k i : Nat) (h : i + k = n) :
    lexFrom a b k i = List.compareLex compare (a.toList.drop i) (b.toList.drop i) := by
  induction k generalizing i with
  | zero =>
    rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ k ih =>
    have hi : i < n := by omega
    have ha : i < a.toList.length := by simpa using hi
    have hb : i < b.toList.length := by simpa using hi
    rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
    have hga : a.toArray.getD i 0 = a.toList[i] := by simp [Array.getD, hi]
    have hgb : b.toArray.getD i 0 = b.toList[i] := by simp [Array.getD, hi]
    simp only [lexFrom, hga, hgb, List.compareLex]
    cases compare a.toList[i] b.toList[i] with
    | lt => rfl
    | eq => exact ih (i + 1) (by omega)
    | gt => rfl

/-- `lexArray` is Hex's `Mono.lex`. -/
theorem lexArray_eq_lex {n : Nat} : (lexArray : Mono n → Mono n → Ordering) = Mono.lex := by
  funext a b
  rw [lexArray, lexFrom_eq a b n 0 (by omega)]
  rfl

/-- `lexArray` is a monomial order, as `Mono.lex` is. -/
instance {n : Nat} : IsMonomialOrder (lexArray : Mono n → Mono n → Ordering) := by
  rw [lexArray_eq_lex]
  infer_instance

/-- `lexArray` is transitive, as `Mono.lex` is. -/
instance {n : Nat} : Std.TransCmp (lexArray : Mono n → Mono n → Ordering) := by
  rw [lexArray_eq_lex]
  infer_instance

/-- `lexArray` says `.eq` exactly for equal vectors, as `Mono.lex` does. -/
instance {n : Nat} : Std.LawfulEqCmp (lexArray : Mono n → Mono n → Ordering) := by
  rw [lexArray_eq_lex]
  infer_instance

end SympyProofs.Calculus.RischExpLog
