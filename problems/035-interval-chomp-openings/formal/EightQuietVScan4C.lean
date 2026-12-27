import EightQuietVScan
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}
theorem scan4_16 : spanCheck 4 16 := by decide +kernel
theorem scan4_17 : spanCheck 4 17 := by decide +kernel
theorem scan4_18 : spanCheck 4 18 := by decide +kernel
theorem scan4_19 : spanCheck 4 19 := by decide +kernel
theorem scan4_20 : spanCheck 4 20 := by decide +kernel
theorem scan4_21 : spanCheck 4 21 := by decide +kernel
theorem scan4_22 : spanCheck 4 22 := by decide +kernel
theorem scan4_23 : spanCheck 4 23 := by decide +kernel
end
end Interval.Eight.Little
