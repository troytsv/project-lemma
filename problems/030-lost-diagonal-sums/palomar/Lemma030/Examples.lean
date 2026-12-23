module

public import Lemma030.Endpoint

@[expose] public section

/-! Direct checks on the summands. In order, the first four examples
test the conclusion, the lower limit three, and the two size allowances. -/
namespace Reflection
open Finset

abbrev recordPair {p : ℕ} (A B : Finset (ZMod p)) (k n t s : ℕ) :=
  A.card = k ∧ B.card = n ∧ (restricted A B).card = t ∧ (sums A B).card = s

theorem witness11 : recordPair (p := 11) {0,1,2,5} {0,1,2,5} 4 4 6 9 := by decide +kernel
theorem witness7 : recordPair (p := 7) {0,1,3,4} {0,1} 4 2 4 6 := by decide +kernel
theorem witness13 : recordPair (p := 13) {0,1,3,7,8,9,11} {0,1,3,9} 7 4 9 13 := by
  decide +kernel
theorem witness5 : recordPair (p := 13) {0,1,3,8,9} {0,1,3,8,9} 5 5 8 12 := by
  decide +kernel

theorem witness19 : recordPair (p := 19) {0,1,3,12,14,15,17} {0,1,3,12,14,15}
    7 6 13 19 := by decide +kernel

theorem witness17 : Free ({0,1,3,7,8} : Finset (ZMod 17)) ∧
    (values ({0,1,3,7,8} : Finset (ZMod 17))).card = 16 := by decide +kernel

theorem very_small : recordPair (p := 3) {0,1} {0,1} 2 2 1 3 := by decide +kernel

theorem need_free : ¬Free ({0,1,2,3,4} : Finset (ZMod 19)) ∧
    (values ({0,1,2,3,4} : Finset (ZMod 19))).card = 13 := by decide +kernel

end Reflection
