import EightQuietVScan
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}
theorem scan3_8 : spanCheck 3 8 := by decide +kernel
theorem scan3_9 : spanCheck 3 9 := by decide +kernel
theorem scan3_10 : spanCheck 3 10 := by decide +kernel
theorem scan3_11 : spanCheck 3 11 := by decide +kernel
theorem scan3_12 : spanCheck 3 12 := by decide +kernel
theorem scan3_13 : spanCheck 3 13 := by decide +kernel
theorem scan3_14 : spanCheck 3 14 := by decide +kernel
theorem scan3_15 : spanCheck 3 15 := by decide +kernel
end
end Interval.Eight.Little
