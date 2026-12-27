import TinyEightLowVKernel
namespace Interval.Eight.Rock.V
open Cube
noncomputable section
variable {a g t u n v i j k m x y z r e f b d p h l : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000

theorem four0 : Audit 4 0 := by decide +kernel
theorem four1 : Audit 4 1 := by decide +kernel
theorem four2 : Audit 4 2 := by decide +kernel
theorem four3 : Audit 4 3 := by decide +kernel
theorem four4 : Audit 4 4 := by decide +kernel
theorem audit (hg:g=3 ∨ g=4) (hr:r<5) : Audit g r := by
  rcases hg with rfl|rfl
  · rcases (by omega : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4) with rfl|rfl|rfl|rfl|rfl
    exact three0
    exact three1
    exact three2
    exact three3
    exact three4
  rcases (by omega : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4) with rfl|rfl|rfl|rfl|rfl
  exact four0
  exact four1
  exact four2
  exact four3
  exact four4

#print axioms audit

end
end Interval.Eight.Rock.V

