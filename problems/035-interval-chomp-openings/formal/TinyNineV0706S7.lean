import TinyNineV0706Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0706
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok32 : node model 7 6 B07 B06 R J 32 := by unfold node; decide +kernel
theorem ok33 : node model 7 6 B07 B06 R J 33 := by unfold node; decide +kernel
theorem ok34 : node model 7 6 B07 B06 R J 34 := by unfold node; decide +kernel
theorem ok35 : node model 7 6 B07 B06 R J 35 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0706
