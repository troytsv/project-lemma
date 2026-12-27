import EightQuietVScan
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}
theorem scan3_2 : spanCheck 3 2 := by decide +kernel
theorem scan3_3 : spanCheck 3 3 := by decide +kernel
theorem scan3_4 : spanCheck 3 4 := by decide +kernel
theorem scan3_5 : spanCheck 3 5 := by decide +kernel
theorem scan3_6 : spanCheck 3 6 := by decide +kernel
theorem scan3_7 : spanCheck 3 7 := by decide +kernel
end
end Interval.Eight.Little
