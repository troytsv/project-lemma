import EightQuietVScan
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}
theorem scan4_1 : spanCheck 4 1 := by decide +kernel
theorem scan4_2 : spanCheck 4 2 := by decide +kernel
theorem scan4_3 : spanCheck 4 3 := by decide +kernel
theorem scan4_4 : spanCheck 4 4 := by decide +kernel
theorem scan4_5 : spanCheck 4 5 := by decide +kernel
theorem scan4_6 : spanCheck 4 6 := by decide +kernel
theorem scan4_7 : spanCheck 4 7 := by decide +kernel
end
end Interval.Eight.Little
