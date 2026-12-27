import TinyEightLowLatePress
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l c:Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000
theorem test34_0 : Tests 3 4 0 := by decide +kernel
theorem test34_1 : Tests 3 4 1 := by decide +kernel
theorem test34_2 : Tests 3 4 2 := by decide +kernel
theorem test34_3 : Tests 3 4 3 := by decide +kernel
theorem test34_4 : Tests 3 4 4 := by decide +kernel
theorem test34_5 : Tests 3 4 5 := by decide +kernel
theorem test34_6 : Tests 3 4 6 := by decide +kernel
theorem test34_7 : Tests 3 4 7 := by decide +kernel
theorem audit34 : Audit 3 4 := by
  rintro ⟨i,l⟩
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact test34_0
  exact test34_1
  exact test34_2
  exact test34_3
  exact test34_4
  exact test34_5
  exact test34_6
  exact test34_7

theorem test36_0 : Tests 3 6 0 := by decide +kernel
theorem test36_1 : Tests 3 6 1 := by decide +kernel
theorem test36_2 : Tests 3 6 2 := by decide +kernel
theorem test36_3 : Tests 3 6 3 := by decide +kernel
theorem test36_4 : Tests 3 6 4 := by decide +kernel
theorem test36_5 : Tests 3 6 5 := by decide +kernel
theorem test36_6 : Tests 3 6 6 := by decide +kernel
theorem test36_7 : Tests 3 6 7 := by decide +kernel
theorem audit36 : Audit 3 6 := by
  rintro ⟨i,l⟩
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact test36_0
  exact test36_1
  exact test36_2
  exact test36_3
  exact test36_4
  exact test36_5
  exact test36_6
  exact test36_7

theorem test38_0 : Tests 3 8 0 := by decide +kernel
theorem test38_1 : Tests 3 8 1 := by decide +kernel
theorem test38_2 : Tests 3 8 2 := by decide +kernel
theorem test38_3 : Tests 3 8 3 := by decide +kernel
theorem test38_4 : Tests 3 8 4 := by decide +kernel
theorem test38_5 : Tests 3 8 5 := by decide +kernel
theorem test38_6 : Tests 3 8 6 := by decide +kernel
theorem test38_7 : Tests 3 8 7 := by decide +kernel
theorem audit38 : Audit 3 8 := by
  rintro ⟨i,l⟩
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact test38_0
  exact test38_1
  exact test38_2
  exact test38_3
  exact test38_4
  exact test38_5
  exact test38_6
  exact test38_7

theorem test310_0 : Tests 3 10 0 := by decide +kernel
theorem test310_1 : Tests 3 10 1 := by decide +kernel
theorem test310_2 : Tests 3 10 2 := by decide +kernel
theorem test310_3 : Tests 3 10 3 := by decide +kernel
theorem test310_4 : Tests 3 10 4 := by decide +kernel
theorem test310_5 : Tests 3 10 5 := by decide +kernel
theorem test310_6 : Tests 3 10 6 := by decide +kernel
theorem test310_7 : Tests 3 10 7 := by decide +kernel
theorem audit310 : Audit 3 10 := by
  rintro ⟨i,l⟩
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact test310_0
  exact test310_1
  exact test310_2
  exact test310_3
  exact test310_4
  exact test310_5
  exact test310_6
  exact test310_7

end
end Interval.Eight.Sunset

