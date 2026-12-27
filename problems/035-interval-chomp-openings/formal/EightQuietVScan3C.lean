import EightQuietVScan
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}
theorem scan3_16 : spanCheck 3 16 := by decide +kernel
theorem scan3_17 : spanCheck 3 17 := by decide +kernel
theorem scan3_18 : spanCheck 3 18 := by decide +kernel
theorem scan3_19 : spanCheck 3 19 := by decide +kernel
theorem scan3_20 : spanCheck 3 20 := by decide +kernel
theorem scan3_21 : spanCheck 3 21 := by decide +kernel
theorem scan3_22 : spanCheck 3 22 := by decide +kernel
theorem scan3_23 : spanCheck 3 23 := by decide +kernel
end
end Interval.Eight.Little
