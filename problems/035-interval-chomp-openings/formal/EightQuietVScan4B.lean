import EightQuietVScan
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}
theorem scan4_8 : spanCheck 4 8 := by decide +kernel
theorem scan4_9 : spanCheck 4 9 := by decide +kernel
theorem scan4_10 : spanCheck 4 10 := by decide +kernel
theorem scan4_11 : spanCheck 4 11 := by decide +kernel
theorem scan4_12 : spanCheck 4 12 := by decide +kernel
theorem scan4_13 : spanCheck 4 13 := by decide +kernel
theorem scan4_14 : spanCheck 4 14 := by decide +kernel
theorem scan4_15 : spanCheck 4 15 := by decide +kernel
end
end Interval.Eight.Little
