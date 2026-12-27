import TinyNineV0504Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0504
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok24 : node model 5 4 B05 B04 R J 24 := by unfold node; decide +kernel
theorem ok25 : node model 5 4 B05 B04 R J 25 := by unfold node; decide +kernel
theorem ok26 : node model 5 4 B05 B04 R J 26 := by unfold node; decide +kernel
theorem ok27 : node model 5 4 B05 B04 R J 27 := by unfold node; decide +kernel
theorem ok28 : node model 5 4 B05 B04 R J 28 := by unfold node; decide +kernel
theorem ok29 : node model 5 4 B05 B04 R J 29 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0504
