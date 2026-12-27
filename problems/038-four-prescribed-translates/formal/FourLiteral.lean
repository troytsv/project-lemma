import FourShape
import Mathlib.Data.ZMod.Basic

/-! Literal equality and strict neighbors for the four-shift sumset. -/

namespace AbelianFour.Literal

abbrev Point := ZMod 3 × ZMod 3

def rows : Finset Point := {(0,0),(0,1),(1,0),(1,1)}

def shifts : Finset Point := {(0,0),(0,1),(1,2),(2,2)}

/-- These four rows and four shifts have every sum except `(2,1)`. -/
theorem eight_sums :
    AbelianTriple.Free rows ∧ AbelianTriple.Free shifts ∧
    rows.card = 4 ∧ shifts.card = 4 ∧
    AbelianTriple.sums rows shifts =
      {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,2)} ∧
    (AbelianTriple.sums rows shifts).card = 8 ∧
    (AbelianTriple.sums rows shifts).card = 2 * rows.card := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AbelianTriple.Free
    decide +kernel
  · unfold AbelianTriple.Free
    decide +kernel
  all_goals decide +kernel

/-- Using the row square as the shift square yields the entire nine-point group. -/
theorem nine_sums :
    AbelianTriple.Free rows ∧ rows.card = 4 ∧
    AbelianTriple.sums rows rows =
      {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)} ∧
    (AbelianTriple.sums rows rows).card = 9 ∧
    (AbelianTriple.sums rows rows).card ≠ 2 * rows.card := by
  refine ⟨eight_sums.1, eight_sums.2.2.1, ?_, ?_, ?_⟩ <;> decide +kernel

end AbelianFour.Literal
