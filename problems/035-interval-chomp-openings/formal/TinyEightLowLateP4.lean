import TinyEightLowLatePress
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l c:Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000
theorem test48_0 : Tests 4 8 0 := by decide +kernel
theorem test48_1 : Tests 4 8 1 := by decide +kernel
theorem test48_2 : Tests 4 8 2 := by decide +kernel
theorem test48_3 : Tests 4 8 3 := by decide +kernel
theorem test48_4 : Tests 4 8 4 := by decide +kernel
theorem test48_5 : Tests 4 8 5 := by decide +kernel
theorem test48_6 : Tests 4 8 6 := by decide +kernel
theorem test48_7 : Tests 4 8 7 := by decide +kernel
theorem audit48 : Audit 4 8 := by
  rintro ⟨i,l⟩
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact test48_0
  exact test48_1
  exact test48_2
  exact test48_3
  exact test48_4
  exact test48_5
  exact test48_6
  exact test48_7

theorem test410_0 : Tests 4 10 0 := by decide +kernel
theorem test410_1 : Tests 4 10 1 := by decide +kernel
theorem test410_2 : Tests 4 10 2 := by decide +kernel
theorem test410_3 : Tests 4 10 3 := by decide +kernel
theorem test410_4 : Tests 4 10 4 := by decide +kernel
theorem test410_5 : Tests 4 10 5 := by decide +kernel
theorem test410_6 : Tests 4 10 6 := by decide +kernel
theorem test410_7 : Tests 4 10 7 := by decide +kernel
theorem audit410 : Audit 4 10 := by
  rintro ⟨i,l⟩
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact test410_0
  exact test410_1
  exact test410_2
  exact test410_3
  exact test410_4
  exact test410_5
  exact test410_6
  exact test410_7

end
end Interval.Eight.Sunset

